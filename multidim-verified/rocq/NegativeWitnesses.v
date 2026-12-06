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
    WITNESS stem=bound_unsigned_wrap class=bug file=segmentation.ml lines=166-184 diff=bug_multidim_unsigned_wrap_bound
    WITNESS stem=incr_unsigned_wrap class=bug file=cell_memory.ml lines=234-249 diff=bug_multidim_unsigned_wrap_incr
    WITNESS stem=add_index_out_of_range class=bug file=abstract_offset.ml lines=96-115 diff=bug_multidim_pointer_index_range
    WITNESS stem=empty_segmentation class=bug file=segmentation.ml lines=515-518 diff=bug_multidim_partition_empty_crash
    WITNESS stem=copy_loses_referers class=bug file=cell_memory.ml lines=310-343,626-637 diff=bug_multidim_copy_loses_referers
    WITNESS stem=scope_drops_referers class=bug file=cell_memory.ml lines=212-217,741-747 diff=bug_multidim_scope_drops_referers
    WITNESS stem=memexec_stale_bounds class=bug file=cell_memory.ml lines=774-780 diff=bug_multidim_memexec_stale_bounds
    WITNESS stem=linearity_addrof class=bug file=segmentation.ml lines=137-160 diff=bug_multidim_linearity_addrof
    WITNESS stem=oracle_addrof_crash class=bug file=cell_oracle.ml lines=42-45 diff=bug_multidim_oracle_addrof_crash
    WITNESS stem=weak_erase_array_bounds class=design file=typed_memory.ml lines=252-253 diff=none

    The entries [raw_union_padding], [bound_unsigned_wrap],
    [incr_unsigned_wrap], [add_index_out_of_range], [empty_segmentation] and
    [weak_erase_array_bounds] are stated on the types and operations of
    Multidim_core.  The five others are defects of the glue around the
    verified core ([cell_memory.ml], [cell_oracle.ml], and the expressions
    inside the bounds, which Multidim_core restricts to a variable plus a
    constant).  Multidim_core has no model of that glue: their theorems are
    about REDUCED models defined in this file from the cited lines (a table
    of referers for the first three, a small expression type for the two
    others).  They state the mechanism of each defect; the live evidence is
    the replay of the differential probe. *)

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

(** ========================================================================= *)
(** incr_unsigned_wrap                                                        *)
(** ========================================================================= *)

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
Theorem refute_incr_unsigned_wrap : ~ incr_unsigned_spec 32 guard_upstream.
Proof.
  intros H.
  specialize (H o_top (fun _ => 0) w_env_after_decr 0 (-1) (o_top_sound _) eq_refl).
  assert (Hc : env_incr_unsigned 32 (fun _ => 0) w_env_after_decr 0 (-1)).
  { split; [| reflexivity]. intros y Hy. unfold w_env_after_decr.
    destruct (Z.eqb_spec y 0) as [Heq|Hne]; [contradiction | reflexivity]. }
  specialize (H Hc). destruct H as [_ H]. cbv in H. discriminate H.
Qed.

Theorem fixed_incr_unsigned_wrap_satisfies_spec : forall bits,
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

(** ========================================================================= *)
(** Reduced model of the referers of cell_memory.ml                           *)
(** ========================================================================= *)

(** cell_memory.ml keeps, for every variable, the set of the bases whose
    memory has a bound that uses the variable (its referers).  An assignment
    to the variable rewrites the bounds of its referers only.  The reduced
    state has one optional bound per base ([None]: no symbolic bound) and
    the table of referers. *)
Record rstate : Type := mk_rstate {
  rs_bound : Z -> option mbound;
  rs_refs : var_id -> list Z
}.

(** Every base whose bound uses a variable is a referer of the variable. *)
Definition ref_inv (st : rstate) : Prop :=
  forall b bd x, rs_bound st b = Some bd -> In x (mb_vars bd) -> In b (rs_refs st x).

Lemma zmem_in : forall b l, In b l -> zmem b l = true.
Proof.
  intros b l. induction l as [|x q IH]; simpl; [contradiction |].
  intros [H|H].
  - subst x. rewrite Z.eqb_refl. reflexivity.
  - rewrite (IH H). apply orb_true_r.
Qed.

(** [update_var_references] (cell_memory.ml:234-249) for [x = x + d]: the
    bounds of the referers of [x] are rewritten ([None] when the rewriting
    fails: the bound is forgotten). *)
Definition assign_refs (x : var_id) (d : Z) (st : rstate) : rstate :=
  mk_rstate
    (fun b =>
       if zmem b (rs_refs st x) then
         match rs_bound st b with
         | Some bd => mb_incr x (Some d) bd
         | None => None
         end
       else rs_bound st b)
    (rs_refs st).

(** After the assignment, every bound that is kept denotes the cell it
    denoted before. *)
Definition assign_spec (op : var_id -> Z -> rstate -> rstate) : Prop :=
  forall st x d e e' b bd',
    ref_inv st -> env_incr e e' x (Some d) ->
    rs_bound (op x d st) b = Some bd' ->
    exists bd, rs_bound st b = Some bd /\ eval_bound e' bd' = eval_bound e bd.

(** An operation of the domain keeps the invariant of the referers. *)
Definition ref_inv_spec (op : rstate -> rstate) : Prop :=
  forall st, ref_inv st -> ref_inv (op st).

(** One array [0] whose bound is the variable [0]. *)
Definition w_rstate : rstate :=
  mk_rstate (fun b => if Z.eqb b 0 then Some (BVar 0 0) else None)
            (fun x => if Z.eqb x 0 then [0] else []).

Lemma w_rstate_inv : ref_inv w_rstate.
Proof.
  intros b bd x Hb Hx. unfold w_rstate in *. simpl in *.
  destruct (Z.eqb_spec b 0) as [Hb0|Hb0]; [| discriminate].
  inversion Hb. subst bd b. simpl in Hx. destruct Hx as [Hx|Hx]; [| contradiction].
  subst x. simpl. left. reflexivity.
Qed.

(** ========================================================================= *)
(** memexec_stale_bounds                                                      *)
(** ========================================================================= *)

(** cell_memory.ml:774-780: the replay of a cached call restores the value
    of the variables that the callee modified, and no assignment is seen:
    the bounds are left as they were. *)
Definition assign_replay (_ : var_id) (_ : Z) (st : rstate) : rstate := st.

Theorem refute_memexec_stale_bounds : ~ assign_spec assign_replay.
Proof.
  intros H.
  assert (He : env_incr (fun _ => 0) (fun y => if Z.eqb y 0 then 1 else 0) 0 (Some 1)).
  { split; [| reflexivity]. intros y Hy.
    destruct (Z.eqb_spec y 0) as [Heq|Hne]; [contradiction | reflexivity]. }
  destruct (H w_rstate 0 1 _ _ 0 (BVar 0 0) w_rstate_inv He eq_refl) as [bd [Hb Hv]].
  inversion Hb. subst bd. cbv in Hv. discriminate Hv.
Qed.

Theorem fixed_memexec_stale_bounds_satisfies_spec : assign_spec assign_refs.
Proof.
  intros st x d e e' b bd' Hinv He Hb. unfold assign_refs in Hb. simpl in Hb.
  destruct (zmem b (rs_refs st x)) eqn:Ez.
  - destruct (rs_bound st b) as [bd|] eqn:Eb; [| discriminate].
    exists bd. split; [reflexivity |]. eapply mb_incr_sound; eassumption.
  - exists bd'. split; [exact Hb |].
    destruct bd' as [c|y c]; simpl; [reflexivity |].
    destruct He as [Hother _]. rewrite Hother; [reflexivity |].
    intros Hyx. subst y.
    assert (Hin : In b (rs_refs st x)) by (apply (Hinv b (BVar x c) x Hb); simpl; left; reflexivity).
    rewrite (zmem_in _ _ Hin) in Ez. discriminate Ez.
Qed.

(** ========================================================================= *)
(** copy_loses_referers                                                       *)
(** ========================================================================= *)

(** cell_memory.ml:310-343: the copy of a memory to another base copies the
    bounds and leaves the referers as they were. *)
Definition copy_upstream (dst src : Z) (st : rstate) : rstate :=
  mk_rstate (fun b => if Z.eqb b dst then rs_bound st src else rs_bound st b) (rs_refs st).

(** The destination becomes a referer of the variables of the copied
    bound. *)
Definition copy_fixed (dst src : Z) (st : rstate) : rstate :=
  mk_rstate
    (fun b => if Z.eqb b dst then rs_bound st src else rs_bound st b)
    (fun x =>
       match rs_bound st src with
       | Some bd => if zmem x (mb_vars bd) then dst :: rs_refs st x else rs_refs st x
       | None => rs_refs st x
       end).

Theorem refute_copy_loses_referers : ~ ref_inv_spec (copy_upstream 1 0).
Proof.
  intros H. specialize (H w_rstate w_rstate_inv 1 (BVar 0 0) 0 eq_refl (or_introl eq_refl)).
  simpl in H. destruct H as [H|H]; [discriminate H | contradiction].
Qed.

Theorem fixed_copy_loses_referers_satisfies_spec : forall dst src,
  ref_inv_spec (copy_fixed dst src).
Proof.
  intros dst src st Hinv b bd x Hb Hx. unfold copy_fixed in *. simpl in *.
  destruct (Z.eqb_spec b dst) as [Heq|Hne].
  - subst b. rewrite Hb. rewrite (zmem_in _ _ Hx). left. reflexivity.
  - pose proof (Hinv b bd x Hb Hx) as Hin.
    destruct (rs_bound st src) as [bs|]; [| exact Hin].
    destruct (zmem x (mb_vars bs)); [right |]; exact Hin.
Qed.

(** The consequence: after the copy, the assignment that is correct under
    the invariant leaves the bound of the copy as it was. *)
Theorem companion_copy_loses_referers_stale :
  rs_bound (assign_refs 0 1 (copy_upstream 1 0 w_rstate)) 1 = Some (BVar 0 0) /\
  rs_bound (assign_refs 0 1 (copy_fixed 1 0 w_rstate)) 1 = Some (BVar 0 (-1)).
Proof. split; reflexivity. Qed.

(** ========================================================================= *)
(** scope_drops_referers                                                      *)
(** ========================================================================= *)

(** cell_memory.ml:212-217 and 741-747: [eva_domain_scope] removes the entry
    of a variable that leaves the scope, with its set of referers; the
    bounds that use the variable stay. *)
Definition scope_upstream (x : var_id) (st : rstate) : rstate :=
  mk_rstate (rs_bound st) (fun y => if Z.eqb y x then [] else rs_refs st y).

(** The bounds that use the variable are forgotten with its referers. *)
Definition scope_fixed (x : var_id) (st : rstate) : rstate :=
  mk_rstate
    (fun b =>
       match rs_bound st b with
       | Some bd => if zmem x (mb_vars bd) then None else Some bd
       | None => None
       end)
    (fun y => if Z.eqb y x then [] else rs_refs st y).

Theorem refute_scope_drops_referers : ~ ref_inv_spec (scope_upstream 0).
Proof.
  intros H. exact (H w_rstate w_rstate_inv 0 (BVar 0 0) 0 eq_refl (or_introl eq_refl)).
Qed.

Theorem fixed_scope_drops_referers_satisfies_spec : forall x, ref_inv_spec (scope_fixed x).
Proof.
  intros x st Hinv b bd y Hb Hy. unfold scope_fixed in *. simpl in *.
  destruct (rs_bound st b) as [bd0|] eqn:Eb; [| discriminate].
  destruct (zmem x (mb_vars bd0)) eqn:Ez; [discriminate |].
  inversion Hb. subst bd0.
  destruct (Z.eqb_spec y x) as [Heq|Hne].
  - subst y. rewrite (zmem_in _ _ Hy) in Ez. discriminate Ez.
  - exact (Hinv b bd y Eb Hy).
Qed.

(** ========================================================================= *)
(** Reduced model of the expressions inside the bounds                        *)
(** ========================================================================= *)

(** Upstream bounds hold C expressions.  [EAddrDiff j] stands for
    [&b[j] - &b[0]], whose value is the value of [j]. *)
Inductive bexp : Type :=
| EConst (c : Z)
| EVar (x : var_id)
| EAdd (a b : bexp)
| EAddrDiff (j : var_id).

Fixpoint bexp_eval (e : env) (ex : bexp) : Z :=
  match ex with
  | EConst c => c
  | EVar x => e x
  | EAdd a b => bexp_eval e a + bexp_eval e b
  | EAddrDiff j => e j
  end.

(** ========================================================================= *)
(** linearity_addrof                                                          *)
(** ========================================================================= *)

(** [Bound.linearity] (segmentation.ml:137-160): the coefficient of a
    variable in an expression; the walk stops at [AddrOf] and answers 0. *)
Fixpoint linearity_upstream (x : var_id) (ex : bexp) : Z :=
  match ex with
  | EConst _ => 0
  | EVar y => if Z.eqb y x then 1 else 0
  | EAdd a b => linearity_upstream x a + linearity_upstream x b
  | EAddrDiff _ => 0
  end.

Fixpoint linearity_fixed (x : var_id) (ex : bexp) : Z :=
  match ex with
  | EConst _ => 0
  | EVar y => if Z.eqb y x then 1 else 0
  | EAdd a b => linearity_fixed x a + linearity_fixed x b
  | EAddrDiff j => if Z.eqb j x then 1 else 0
  end.

(** [Bound.incr] relies on it: adding [d] to the variable adds the
    coefficient times [d] to the expression. *)
Definition linearity_spec (lin : var_id -> bexp -> Z) : Prop :=
  forall x ex e e' d,
    env_incr e e' x (Some d) -> bexp_eval e' ex = bexp_eval e ex + lin x ex * d.

Theorem refute_linearity_addrof : ~ linearity_spec linearity_upstream.
Proof.
  intros H.
  assert (He : env_incr (fun _ => 0) (fun y => if Z.eqb y 0 then 1 else 0) 0 (Some 1)).
  { split; [| reflexivity]. intros y Hy.
    destruct (Z.eqb_spec y 0) as [Heq|Hne]; [contradiction | reflexivity]. }
  specialize (H 0 (EAddrDiff 0) _ _ 1 He). cbv in H. discriminate H.
Qed.

Theorem fixed_linearity_addrof_satisfies_spec : linearity_spec linearity_fixed.
Proof.
  intros x ex e e' d [Hother Hx].
  induction ex as [c|y|a IHa b IHb|j]; simpl.
  - lia.
  - destruct (Z.eqb_spec y x) as [Heq|Hne]; [subst y; lia | rewrite (Hother y Hne); lia].
  - rewrite IHa, IHb. ring.
  - destruct (Z.eqb_spec j x) as [Heq|Hne]; [subst j; lia | rewrite (Hother j Hne); lia].
Qed.

(** ========================================================================= *)
(** oracle_addrof_crash                                                       *)
(** ========================================================================= *)

(** segmentation.ml:139-140 accepts an expression with [AddrOf] as a bound;
    the oracle of the domain (cell_oracle.ml:42-45) stops the analysis on
    it ([None] is the fatal error "This type of array index expression is
    not supported"). *)
Definition accept_upstream (_ : bexp) : bool := true.

Fixpoint oracle_upstream (o : oracle) (ex : bexp) : option IvalSpec.itv :=
  match ex with
  | EConst c => Some (IvalSpec.inject_singleton c)
  | EVar x => Some (o x)
  | EAdd a b =>
    match oracle_upstream o a, oracle_upstream o b with
    | Some _, Some _ => Some IvalSpec.top
    | _, _ => None
    end
  | EAddrDiff _ => None
  end.

(** The same oracle, with the unknown interval for what it cannot
    evaluate. *)
Fixpoint oracle_fixed (o : oracle) (ex : bexp) : option IvalSpec.itv :=
  match ex with
  | EConst c => Some (IvalSpec.inject_singleton c)
  | EVar x => Some (o x)
  | EAdd a b =>
    match oracle_fixed o a, oracle_fixed o b with
    | Some _, Some _ => Some IvalSpec.top
    | _, _ => None
    end
  | EAddrDiff _ => Some IvalSpec.top
  end.

(** The oracle answers on every expression that is accepted as a bound. *)
Definition oracle_total_spec (accept : bexp -> bool)
    (orc : oracle -> bexp -> option IvalSpec.itv) : Prop :=
  forall o ex, accept ex = true -> orc o ex <> None.

Theorem refute_oracle_addrof_crash : ~ oracle_total_spec accept_upstream oracle_upstream.
Proof. intros H. apply (H o_top (EAddrDiff 0) eq_refl). reflexivity. Qed.

Theorem fixed_oracle_addrof_crash_satisfies_spec :
  oracle_total_spec accept_upstream oracle_fixed.
Proof.
  intros o ex _. induction ex as [c|y|a IHa b IHb|j]; simpl; try discriminate.
  destruct (oracle_fixed o a); [| contradiction IHa; reflexivity].
  destruct (oracle_fixed o b); [discriminate | contradiction IHb; reflexivity].
Qed.

