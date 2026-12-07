From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec.
From OffsetmapVerified Require Import BitVal TrOffset VOrUninit.
From ModelVerified Require Import ModelTypes LmapModel.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes.
Import ListNotations.

Open Scope Z_scope.

(** * Split, watchpoint and miscellaneous builtins, and the contract-only
    builtins of [__fc_builtin.h].

    - [builtins_split.ml]: [Frama_C_builtin_split] (and its [_pointer] and
      [_all] variants, which call [split_v] on other lvalues).
    - [builtins_watchpoint.ml]: [Frama_C_watch_value], [Frama_C_watch_cardinal].
    - [builtins_split.ml]: [Frama_C_abstract_min], [_max], [_cardinal].
    - [Frama_C_interval], [Frama_C_float_interval], [Frama_C_double_interval]
      and [Frama_C_make_unknown] are not OCaml builtins in 34.0~beta: Eva
      interprets their ACSL contract.  They are modelled here as contracts;
      [make_unknown] composes the verified [Cvalue.Model.add_binding] of
      ModelVerified. *)

(** ------------------------------------------------------------------------- *)
(** Split ([split_v], [aux_split]: builtins_split.ml:57-92, 159-176).          *)
(** ------------------------------------------------------------------------- *)

(** The abstract contents of the split lvalue: a finite set of integers (a
    small Ival set) and its [V_Or_Uninitialized] flags. *)
Record split_val : Type := mk_sv {
  sv_set : list Z;
  sv_uninit : bool
}.

(** Concrete contents: [None] is an indeterminate (uninitialized) value. *)
Definition gamma_sv (s : split_val) (c : option Z) : Prop :=
  match c with
  | Some z => In z (sv_set s)
  | None => sv_uninit s = true
  end.

(** [split_v]: when [V.cardinal_less_than v max_card] succeeds, one state per
    value, each restoring the original flags; otherwise the state unchanged.
    A bottom value (only uninitialized) is not split. *)
Definition split_v (max_card : Z) (s : split_val) : list split_val :=
  match sv_set s with
  | [] => [s]
  | l => if Z.leb (Z.of_nat (length l)) max_card
         then map (fun z => mk_sv [z] (sv_uninit s)) l
         else [s]
  end.

Inductive split_outcome : Type :=
| SplitCrash
| SplitStates (l : list split_val).

(** OCaml native integers on a 64-bit host: [-2^62, 2^62 - 1]. *)
Definition ocaml_max_int : Z := 2 ^ 62 - 1.
Definition ocaml_min_int : Z := - 2 ^ 62.

(** Upstream: [Z.to_int (Ival.project_int ...)] raises [Z.Overflow] outside
    the native range, which [aux_split] does not catch. *)
Definition aux_split_upstream (card : Z) (s : split_val) : split_outcome :=
  if Z.ltb ocaml_max_int card || Z.ltb card ocaml_min_int then SplitCrash
  else SplitStates (split_v card s).

(** Fix of bug_split_level_overflow: the level is compared as an integer. *)
Definition aux_split (card : Z) (s : split_val) : split_outcome :=
  SplitStates (split_v card s).

Theorem split_v_cover : forall card s c,
  gamma_sv s c -> exists p, In p (split_v card s) /\ gamma_sv p c.
Proof.
  intros card [l u] c Hc. unfold split_v. cbn [sv_set sv_uninit].
  destruct l as [| z0 l']; [exists (mk_sv [] u); split; [left; reflexivity | exact Hc] |].
  destruct (_ <=? card); [| exists (mk_sv (z0 :: l') u); split; [left; reflexivity | exact Hc]].
  destruct c as [z |].
  - exists (mk_sv [z] u). split; [| left; reflexivity].
    apply in_map_iff. exists z. split; [reflexivity | exact Hc].
  - exists (mk_sv [z0] u). split; [left; reflexivity | exact Hc].
Qed.

Theorem split_v_pieces_included : forall card s p c,
  In p (split_v card s) -> gamma_sv p c -> gamma_sv s c.
Proof.
  intros card [l u] p c Hp Hc. unfold split_v in Hp. cbn [sv_set sv_uninit] in Hp.
  destruct l as [| z0 l'].
  - destruct Hp as [<- | []]. exact Hc.
  - destruct (_ <=? card).
    + apply in_map_iff in Hp. destruct Hp as [z [<- Hz]].
      destruct c as [y |]; simpl in *; [destruct Hc as [<- | []]; exact Hz | exact Hc].
    + destruct Hp as [<- | []]. exact Hc.
Qed.

(** [join (split s) = s] on the value set (cover preservation). *)
Theorem split_v_join_equal : forall card s z,
  In z (sv_set s) <-> exists p, In p (split_v card s) /\ In z (sv_set p).
Proof.
  intros card s z. split.
  - intro H. destruct (split_v_cover card s (Some z) H) as [p [Hp Hz]]. exists p. split; assumption.
  - intros [p [Hp Hz]]. exact (split_v_pieces_included card s p (Some z) Hp Hz).
Qed.

Theorem split_v_flags_preserved : forall card s p,
  In p (split_v card s) -> sv_uninit p = sv_uninit s.
Proof.
  intros card [l u] p Hp. unfold split_v in Hp. cbn [sv_set sv_uninit] in Hp.
  destruct l as [| z0 l']; [destruct Hp as [<- | []]; reflexivity |].
  destruct (_ <=? card).
  - apply in_map_iff in Hp. destruct Hp as [z [<- _]]. reflexivity.
  - destruct Hp as [<- | []]. reflexivity.
Qed.

Theorem aux_split_total_sound : forall card s c,
  gamma_sv s c ->
  exists l, aux_split card s = SplitStates l /\ exists p, In p l /\ gamma_sv p c.
Proof.
  intros card s c H. exists (split_v card s). split; [reflexivity |]. apply split_v_cover. exact H.
Qed.

(** ------------------------------------------------------------------------- *)
(** Watchpoints ([add_watch]: builtins_watchpoint.ml:36-66).                    *)
(** ------------------------------------------------------------------------- *)

Inductive watch_outcome (S : Type) : Type :=
| WatchFatal
| WatchStates (l : list S).

Arguments WatchFatal {S}.
Arguments WatchStates {S} _.

(** [size] and [count] are the singleton projections ([None] when the
    argument is not a constant). *)
Definition add_watch_upstream {S : Type} (size count : option Z) (st : S) : watch_outcome S :=
  match size, count with
  | Some _, Some _ => WatchStates [st]
  | _, _ => WatchFatal
  end.

(** Fix of bug_watch_outside_fatal: a watchpoint that cannot be registered is
    ignored; the state is returned unchanged in every case. *)
Definition add_watch {S : Type} (size count : option Z) (st : S) : watch_outcome S :=
  WatchStates [st].

Theorem add_watch_identity : forall S size count (st : S),
  add_watch size count st = WatchStates [st].
Proof. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** [Frama_C_abstract_min], [_max], [_cardinal] (builtins_split.ml:17-44).     *)
(** ------------------------------------------------------------------------- *)

Fixpoint list_min (z : Z) (l : list Z) : Z :=
  match l with [] => z | y :: r => list_min (Z.min z y) r end.

Fixpoint list_max (z : Z) (l : list Z) : Z :=
  match l with [] => z | y :: r => list_max (Z.max z y) r end.

Definition abstract_min (l : list Z) : option Z :=
  match l with [] => None | z :: r => Some (list_min z r) end.

Definition abstract_max (l : list Z) : option Z :=
  match l with [] => None | z :: r => Some (list_max z r) end.

Lemma list_min_le : forall l z y, (y = z \/ In y l) -> list_min z l <= y.
Proof.
  induction l as [| a r IH]; intros z y H; simpl.
  - destruct H as [-> | []]. lia.
  - destruct H as [Hy | [Hy | H]].
    + subst y. pose proof (IH (Z.min z a) (Z.min z a) (or_introl eq_refl)). lia.
    + subst y. pose proof (IH (Z.min z a) (Z.min z a) (or_introl eq_refl)). lia.
    + apply IH. right. exact H.
Qed.

Lemma list_max_ge : forall l z y, (y = z \/ In y l) -> y <= list_max z l.
Proof.
  induction l as [| a r IH]; intros z y H; simpl.
  - destruct H as [-> | []]. lia.
  - destruct H as [Hy | [Hy | H]].
    + subst y. pose proof (IH (Z.max z a) (Z.max z a) (or_introl eq_refl)). lia.
    + subst y. pose proof (IH (Z.max z a) (Z.max z a) (or_introl eq_refl)). lia.
    + apply IH. right. exact H.
Qed.

Theorem abstract_min_sound : forall l m y, abstract_min l = Some m -> In y l -> m <= y.
Proof.
  intros [| z r] m y H Hy; [discriminate |]. injection H as <-.
  apply list_min_le. destruct Hy as [-> | Hy]; [left | right]; auto.
Qed.

Theorem abstract_max_sound : forall l m y, abstract_max l = Some m -> In y l -> y <= m.
Proof.
  intros [| z r] m y H Hy; [discriminate |]. injection H as <-.
  apply list_max_ge. destruct Hy as [-> | Hy]; [left | right]; auto.
Qed.

(** ------------------------------------------------------------------------- *)
(** Contract-only interval builtins ([__fc_builtin.h]).                         *)
(** ------------------------------------------------------------------------- *)

(** [Frama_C_interval]: [requires order: min <= max; ensures min <= \result
    <= max].  [None] is a violated precondition (invalid alarm, no state). *)
Definition interval_contract (mn mx : Z) : option (Z * Z) :=
  if Z.leb mn mx then Some (mn, mx) else None.

Theorem interval_contract_sound : forall mn mx z,
  mn <= z <= mx -> exists lo hi, interval_contract mn mx = Some (lo, hi) /\ lo <= z <= hi.
Proof.
  intros mn mx z H. exists mn, mx. unfold interval_contract.
  rewrite (proj2 (Z.leb_le mn mx) ltac:(lia)). split; [reflexivity | exact H].
Qed.

Theorem interval_contract_inverted : forall mn mx, mx < mn -> interval_contract mn mx = None.
Proof. intros mn mx H. unfold interval_contract. rewrite (proj2 (Z.leb_gt mn mx) H). reflexivity. Qed.

(** [Frama_C_float_interval] / [Frama_C_double_interval]: behaviors [finite]
    and [infinite_not_nan] both require [min <= max] and ensure a non-NaN
    result in [min, max]; with a NaN bound no behavior applies and the result
    is unconstrained. *)
Inductive fcontract (prec emax : Z) : Type :=
| FC_Alarm : fcontract prec emax
| FC_Result : fval prec emax -> fcontract prec emax.

Arguments FC_Alarm {prec emax}.
Arguments FC_Result {prec emax} _.

Definition float_interval_contract (prec emax : Z) (mn mx : flt prec emax) : fcontract prec emax :=
  if flt_is_nan prec emax mn || flt_is_nan prec emax mx then FC_Result (FvalSpec.top prec emax)
  else if flt_leb prec emax mn mx then FC_Result (FItv mn mx false)
  else FC_Alarm.

(** The contract compares with the ACSL (IEEE) order, where -0 = +0; the
    abstract result uses the total order, so the zero bounds are widened. *)
Definition widen_zero_lo (prec emax : Z) (x : flt prec emax) : flt prec emax :=
  if is_zero_flt prec emax x then flt_neg_zero prec emax else x.

Definition widen_zero_hi (prec emax : Z) (x : flt prec emax) : flt prec emax :=
  if is_zero_flt prec emax x then flt_pos_zero prec emax else x.

Definition float_interval_contract_ieee (prec emax : Z) (mn mx : flt prec emax) : fcontract prec emax :=
  match float_interval_contract prec emax mn mx with
  | FC_Result (FItv lo hi n) =>
      FC_Result (FItv (widen_zero_lo prec emax lo) (widen_zero_hi prec emax hi) n)
  | r => r
  end.

Theorem float_interval_contract_sound : forall prec emax (mn mx r : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax r = false ->
  flt_le mn r -> flt_le r mx ->
  exists v, float_interval_contract prec emax mn mx = FC_Result v /\ gamma v r.
Proof.
  intros prec emax mn mx r Hp Hm Hr H1 H2. unfold float_interval_contract.
  rewrite (flt_le_nan_l _ _ _ _ H1), (flt_le_nan_r _ _ _ _ H2). simpl.
  rewrite (proj2 (flt_leb_le prec emax mn mx Hp Hm (flt_le_nan_l _ _ _ _ H1) (flt_le_nan_r _ _ _ _ H2))
             (flt_le_trans prec emax mn r mx Hp Hm H1 H2)).
  exists (FItv mn mx false). split; [reflexivity |]. unfold gamma. rewrite Hr. split; assumption.
Qed.

Theorem float_interval_contract_nan_bound_top : forall prec emax (mn mx r : flt prec emax),
  1 < prec -> prec < emax ->
  (flt_is_nan prec emax mn = true \/ flt_is_nan prec emax mx = true) ->
  float_interval_contract prec emax mn mx = FC_Result (FvalSpec.top prec emax) /\
  gamma (FvalSpec.top prec emax) r.
Proof.
  intros prec emax mn mx r Hp Hm H. unfold float_interval_contract.
  destruct H as [H | H]; rewrite H; [| rewrite orb_true_r]; (split; [reflexivity | apply top_gamma; assumption]).
Qed.

Theorem float_interval_contract_inverted : forall prec emax (mn mx : flt prec emax),
  1 < prec -> prec < emax -> flt_lt mx mn ->
  float_interval_contract prec emax mn mx = FC_Alarm.
Proof.
  intros prec emax mn mx Hp Hm H. unfold float_interval_contract.
  pose proof H as H'. apply (flt_lt_rank prec emax _ _ Hp Hm) in H'. destruct H' as [Hx [Hn _]].
  rewrite Hn, Hx. simpl. rewrite flt_leb_rank by assumption.
  apply (flt_lt_rank prec emax _ _ Hp Hm) in H. destruct H as [_ [_ H]].
  rewrite (proj2 (Z.leb_gt _ _) H). reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** [Frama_C_make_unknown(p, l)]: [requires \valid(p + (0 .. l-1));           *)
(** assigns p[0 .. l-1] \from Frama_C_entropy_source;                         *)
(** ensures \initialized(p + (0 .. l-1))].  Eva writes an initialized top on    *)
(** the [8 l] bits of the location; it is [Cvalue.Model.add_binding] of        *)
(** ModelVerified with [V_Or_Uninitialized.top].                               *)
(** ------------------------------------------------------------------------- *)

Definition make_unknown (env : model_env) (le exact : bool) (st : model) (loc : location) : model :=
  m_add_binding env le exact st loc vou_top.

Lemma gamma_v_vou_top : forall le w cw, gamma_v le w vou_top cw.
Proof. intros le w cw k Hk. destruct (cw k); simpl; reflexivity || exact I. Qed.

(** Every concrete store allowed by the contract (any initialized bits on
    any target base of the location) is in the concretization of the
    resulting abstract memory. *)
Theorem make_unknown_sound : forall env le exact st loc cs b o n cw,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  cword_all_bits n cw ->
  gamma_model env le (make_unknown env le exact st loc) (cs_write cs b o n cw).
Proof.
  intros env le exact st loc cs b o n cw Hwe Hwm Hwl Hg Hl Hb Hlive Hn Hva Hall.
  unfold make_unknown. eapply m_add_binding_sound; try eassumption.
  - exact vou_top_wf.
  - apply gamma_v_vou_top.
Qed.
