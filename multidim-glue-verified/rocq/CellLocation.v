From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CellLocation: verified multi-base abstract locations and checked          *)
(** inner-array pointer indexing.                                             *)
(**                                                                           *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/cell_location.ml] and                   *)
(** [Abstract_offset.add_index] in [abstract_offset.ml], fixing               *)
(** [pointer_index_range] by exporting [ao_in_bounds] and [add_index_checked] *)
(** and threading the inner-array range check through [cloc_append_offset]    *)
(** and [cloc_of_lval_mem].                                                   *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Checked inner-array indexing ([add_index_checked])                     *)
(** ------------------------------------------------------------------------- *)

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

Theorem ao_in_bounds_sound : forall o e off t p,
  oracle_sound o e ->
  ao_in_bounds o t off = true ->
  gamma_off e off p ->
  path_in_bounds t p.
Proof.
  intros o e off.
  induction off as [ty|lo hi el sub IH|ci s fi sub IH]; intros t p Ho Hb Hg.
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

Theorem add_index_checked_sound : forall o e ty base d o' p,
  add_index_checked o ty base d = Some o' ->
  oracle_sound o e ->
  gamma_off e o' p ->
  path_in_bounds ty p.
Proof.
  intros o e ty base d o' p Ha Ho Hg. unfold add_index_checked in Ha.
  destruct (ao_add_index o base d) as [o1|]; [| discriminate].
  destruct (ao_in_bounds o ty o1) eqn:Eb; [| discriminate].
  inversion Ha. subst o'. eapply ao_in_bounds_sound; eassumption.
Qed.

Theorem add_index_checked_gamma : forall o e ty base d o' p,
  oracle_sound o e ->
  add_index_checked o ty base d = Some o' ->
  gamma_off e base p ->
  gamma_off e o' (path_add_index base (eval_bound e d) p).
Proof.
  intros o e ty base d o' p Ho Ha Hg. unfold add_index_checked in Ha.
  destruct (ao_add_index o base d) as [o1|] eqn:Eadd; [| discriminate].
  destruct (ao_in_bounds o ty o1); [| discriminate].
  inversion Ha. subst o'. eapply ao_add_index_sound; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Multi-base abstract locations ([Cell_location.t])                      *)
(** ------------------------------------------------------------------------- *)

(** A finite association list from bases to [aoffset or_top] ([None] is [`Top]). *)
Definition cloc : Type := list (base_id * option aoffset).

Definition cloc_empty : cloc := [].

Definition cloc_singleton (b : base_id) (off : option aoffset) : cloc :=
  [(b, off)].

Definition cloc_of_var (b : base_id) (ty : mtyp) : cloc :=
  [(b, Some (ao_of_var_address ty))].

Definition cloc_bases (loc : cloc) : list base_id :=
  map fst loc.

Definition cloc_to_singleton (loc : cloc) : option (base_id * option aoffset) :=
  match loc with
  | [p] => Some p
  | _ => None
  end.

Definition cloc_is_singleton (is_weak : base_id -> bool) (o : oracle) (loc : cloc) : bool :=
  match cloc_to_singleton loc with
  | Some (b, Some off) => negb (is_weak b) && ao_is_singleton o off
  | _ => false
  end.

Definition cloc_to_singleton_var (base_typ : base_id -> option mtyp) (loc : cloc) :
    option base_id :=
  match cloc_to_singleton loc with
  | Some (b, Some (ANoOffset t)) =>
    match base_typ b with
    | Some bt => if are_typ_compatible bt t then Some b else None
    | None => None
    end
  | _ => None
  end.

Fixpoint cloc_references (loc : cloc) : list var_id :=
  match loc with
  | [] => []
  | (_, None) :: q => cloc_references q
  | (_, Some off) :: q => ao_references off ++ cloc_references q
  end.

(** Concretization of a multi-base location: a concrete address [(b, p)] is
    represented by [loc] when [b] is mapped in [loc] either to [None] (any
    path) or to [Some off] containing [p]. *)
Definition gamma_cloc (e : env) (loc : cloc) (b : base_id) (p : list pstep) : Prop :=
  exists ooff, In (b, ooff) loc /\
    match ooff with
    | None => True
    | Some off => gamma_off e off p
    end.

Theorem cloc_of_var_sound : forall e b ty,
  gamma_cloc e (cloc_of_var b ty) b [].
Proof.
  intros e b ty. exists (Some (ao_of_var_address ty)).
  split; [left; reflexivity | apply ao_of_var_address_sound].
Qed.

Theorem cloc_bases_sound : forall e loc b p,
  gamma_cloc e loc b p -> In b (cloc_bases loc).
Proof.
  intros e loc b p [ooff [Hin _]]. unfold cloc_bases.
  change b with (fst (b, ooff)). apply in_map. exact Hin.
Qed.

Theorem cloc_is_singleton_sound : forall is_weak o e loc b1 p1 b2 p2,
  oracle_sound o e ->
  cloc_is_singleton is_weak o loc = true ->
  gamma_cloc e loc b1 p1 ->
  gamma_cloc e loc b2 p2 ->
  b1 = b2 /\ p1 = p2.
Proof.
  intros is_weak o e loc b1 p1 b2 p2 Ho Hsing Hg1 Hg2.
  destruct loc as [|[b ooff] [|? ?]]; simpl in Hsing; try discriminate.
  destruct ooff as [off|]; [| discriminate].
  apply andb_true_iff in Hsing. destruct Hsing as [_ Hs].
  destruct Hg1 as [o1 [[H1|H1] G1]]; [| contradiction].
  destruct Hg2 as [o2 [[H2|H2] G2]]; [| contradiction].
  inversion H1. inversion H2. subst.
  split; [reflexivity |]. eapply ao_is_singleton_sound; eassumption.
Qed.

Theorem cloc_references_sound : forall (e e' : env) loc b p,
  (forall x, In x (cloc_references loc) -> e' x = e x) ->
  gamma_cloc e loc b p ->
  gamma_cloc e' loc b p.
Proof.
  intros e e' loc b p Heq [ooff [Hin G]].
  exists ooff. split; [exact Hin |].
  destruct ooff as [off|]; [| exact I].
  eapply ao_references_sound; [| exact G].
  intros x Hx. apply Heq.
  clear G Heq. induction loc as [|[b0 o0] q IH]; simpl in *; [contradiction |].
  destruct Hin as [Hhd|Htl].
  - inversion Hhd. subst. rewrite in_app_iff. left. exact Hx.
  - destruct o0 as [off0|].
    + rewrite in_app_iff. right. apply IH. exact Htl.
    + apply IH. exact Htl.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Checked pointer-offset translation ([cloc_append_offset_checked])      *)
(** ------------------------------------------------------------------------- *)

Definition cloc_add_opt_index (o : oracle) (base_typ : mtyp) (idx : option mbound)
    (base_off : aoffset) : option aoffset :=
  match idx with
  | None => Some base_off
  | Some d => add_index_checked o base_typ base_off d
  end.

Definition cloc_append_offset_checked (ce : comp_env) (o : oracle)
    (base_typ pointed_typ : mtyp) (ival : IvalSpec.itv)
    (idx : option mbound) (sub : option aoffset) : option aoffset :=
  match ao_of_ival ce base_typ pointed_typ ival with
  | None => None
  | Some base_off =>
    match cloc_add_opt_index o base_typ idx base_off with
    | None => None
    | Some base_off' =>
      match sub with
      | None => None
      | Some s => Some (ao_append base_off' s)
      end
    end
  end.

Definition cloc_of_lval_var (b : base_id) (off : option aoffset) : cloc :=
  [(b, off)].

(** Pointer dereference location builder: maps each [(base, bit_ival)] pair
    from the pointer value through [cloc_append_offset_checked], guaranteeing
    that every inner-array index produced by [PlusPI] is range-checked. *)
Definition cloc_of_lval_mem (ce : comp_env) (base_typ : base_id -> option mtyp)
    (o : oracle) (pointed_typ : mtyp) (idx : option mbound) (sub : option aoffset)
    (pts : list (base_id * IvalSpec.itv)) : cloc :=
  map (fun '(b, iv) =>
         let off :=
           match base_typ b with
           | None => None
           | Some bt => cloc_append_offset_checked ce o bt pointed_typ iv idx sub
           end
         in (b, off)) pts.

Theorem cloc_append_offset_checked_in_bounds : forall ce o e bt pt iv idx sub o' p,
  oracle_sound o e ->
  cloc_append_offset_checked ce o bt pt iv idx sub = Some o' ->
  idx <> None ->
  gamma_off e o' p ->
  exists p1 p2, p = p1 ++ p2 /\ path_in_bounds bt p1.
Proof.
  intros ce o e bt pt iv idx sub o' p Ho Happ Hidx Hg.
  unfold cloc_append_offset_checked in Happ.
  destruct (ao_of_ival ce bt pt iv) as [boff|]; [| discriminate].
  destruct idx as [d|]; [| contradiction].
  simpl in Happ.
  destruct (add_index_checked o bt boff d) as [boff'|] eqn:Eadd; [| discriminate].
  destruct sub as [s|]; [| discriminate].
  inversion Happ. subst o'.
  destruct (ao_append_complete e boff' s p Hg) as [p1 [p2 [Hp [G1 _]]]].
  exists p1, p2. split; [exact Hp |].
  eapply add_index_checked_sound; eassumption.
Qed.
