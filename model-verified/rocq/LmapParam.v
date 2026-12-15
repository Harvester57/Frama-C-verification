(** * LmapParam: parametric verified core combinators for Frama-C
    [Lmap.Make_LOffset], preserving Layer 6 [Hptmap_core_rocq] O(log N)
    structural sharing (zero O(N) map flattening on hot paths).

    Covers:
    - Top-level [LMBottom | LMTop | LMMap m] lattice and predicate wrappers
      (fixing upstream [merge ~into:Top] defect, [lmap.ml:703-705]);
    - Per-base map-level decision combinators parameterized over arbitrary
      offsetmap ['om] and value ['v] types and all four [default_contents]
      modes ([DCBottom], [DCTop], [DCConstant], [DCOther]), directly usable
      inside [Hptmap.merge], [Hptmap.inter], [Hptmap.join],
      [Hptmap.binary_predicate], and [Addresses.Bits.fold_i];
    - Verified [lm_paste_offsetmap_step] fixing upstream bug [lmap.ml:491]
      ([had_non_bottom] set only when [paste_slice] yields [Value]);
    - Parametric semantic soundness theorems over abstract base/map
      concretizations, plus instantiation to [ModelVerified.LmapModel]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapModel.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Parametric Lmap types                                          *)
(** ========================================================================= *)

(** Mirrors [Lmap.default_contents] ([lmap.ml:12-16]). *)
Inductive default_contents (V : Type) : Type :=
| DCBottom
| DCTop (v : V)
| DCConstant (v : V)
| DCOther.

Arguments DCBottom {V}.
Arguments DCTop {V} _.
Arguments DCConstant {V} _.
Arguments DCOther {V}.

(** Top-level parametric state [Bottom | Top | Map m] ([lmap.ml:542-545]). *)
Inductive lmap_state (M : Type) : Type :=
| LMBottom
| LMTop
| LMMap (m : M).

Arguments LMBottom {M}.
Arguments LMTop {M}.
Arguments LMMap {M} _.

(** Per-base lookup result ([`Bottom | `Top | `Value om]). *)
Inductive lm_lookup (OM : Type) : Type :=
| LMLBottom
| LMLTop
| LMLValue (om : OM).

Arguments LMLBottom {OM}.
Arguments LMLTop {OM}.
Arguments LMLValue {OM} _.

(** Per-base map update action returned to the Hptmap host without O(N) copying. *)
Inductive lm_update_action (OM : Type) : Type :=
| LMKeep
| LMSet (om : OM)
| LMRemove.

Arguments LMKeep {OM}.
Arguments LMSet {OM} _.
Arguments LMRemove {OM}.

(** Per-base narrow decision: [LMNBottom] signals [NarrowReturnsBottom],
    [LMNNone] drops the key (reverted to default / bottom), [LMNSome om] keeps [om]. *)
Inductive lm_narrow_decision (OM : Type) : Type :=
| LMNBottom
| LMNNone
| LMNSome (om : OM).

Arguments LMNBottom {OM}.
Arguments LMNNone {OM}.
Arguments LMNSome {OM} _.

(** ========================================================================= *)
(** Section 2: Top-level lattice and predicate combinators (9 operations)     *)
(** ========================================================================= *)

Definition lm_is_top {M : Type} (st : lmap_state M) : bool :=
  match st with
  | LMTop => true
  | _ => false
  end.

Definition lm_is_bottom {M : Type} (st : lmap_state M) : bool :=
  match st with
  | LMBottom => true
  | _ => false
  end.

Definition lm_is_reachable {M : Type} (st : lmap_state M) : bool :=
  match st with
  | LMBottom => false
  | LMTop | LMMap _ => true
  end.

Definition lm_is_empty_map {M : Type} (m_is_empty : M -> bool) (st : lmap_state M) : bool :=
  match st with
  | LMMap m => m_is_empty m
  | LMBottom | LMTop => false
  end.

Definition lm_join_top_bot {M : Type} (m_equal : M -> M -> bool) (m_join : M -> M -> M)
  (s1 s2 : lmap_state M) : lmap_state M :=
  match s1, s2 with
  | LMBottom, s | s, LMBottom => s
  | LMTop, _ | _, LMTop => LMTop
  | LMMap m1, LMMap m2 => if m_equal m1 m2 then LMMap m1 else LMMap (m_join m1 m2)
  end.

Definition lm_is_included_top_bot {M : Type} (m_is_included : M -> M -> bool)
  (s1 s2 : lmap_state M) : bool :=
  match s1, s2 with
  | LMBottom, _ => true
  | _, LMBottom => false
  | _, LMTop => true
  | LMTop, _ => false
  | LMMap m1, LMMap m2 => m_is_included m1 m2
  end.

Definition lm_narrow_top_bot {M : Type} (m_equal : M -> M -> bool)
  (m_narrow : M -> M -> option M) (s1 s2 : lmap_state M) : lmap_state M :=
  match s1, s2 with
  | LMBottom, _ | _, LMBottom => LMBottom
  | LMTop, s | s, LMTop => s
  | LMMap m1, LMMap m2 =>
      if m_equal m1 m2 then LMMap m1
      else match m_narrow m1 m2 with
           | None => LMBottom
           | Some m => LMMap m
           end
  end.

(** Total sound widening: matches [lmap.ml:740-746] on all valid inputs
    [s1 <= s2], and remains an upper bound even if called out of precondition. *)
Definition lm_widen_top_bot {M : Type} (m_widen : M -> M -> M)
  (s1 s2 : lmap_state M) : lmap_state M :=
  match s1, s2 with
  | LMTop, _ | _, LMTop => LMTop
  | LMBottom, s => s
  | s, LMBottom => s
  | LMMap m1, LMMap m2 => LMMap (m_widen m1 m2)
  end.

(** Verified [merge ~into t]: preserves [LMTop] when [into = LMTop]
    (fixing upstream [lmap.ml:703-705]). *)
Definition lm_merge_top_bot {M : Type} (m_merge : M -> M -> M)
  (into t : lmap_state M) : lmap_state M :=
  match into, t with
  | LMBottom, _ | _, LMBottom => LMBottom
  | LMTop, _ | _, LMTop => LMTop
  | LMMap m1, LMMap m2 => LMMap (m_merge m1 m2)
  end.

(** ========================================================================= *)
(** Section 3: Per-base O(log N) map-level decision combinators (12 ops)      *)
(** ========================================================================= *)

Definition lm_find_base_or_default {M OM : Type}
  (m_find_opt : M -> option OM) (default_om : or_bottom OM)
  (st : lmap_state M) : lm_lookup OM :=
  match st with
  | LMBottom => LMLBottom
  | LMTop => LMLTop
  | LMMap m =>
      match m_find_opt m with
      | Some om => LMLValue om
      | None =>
          match default_om with
          | Bottom => LMLBottom
          | Value d => LMLValue d
          end
      end
  end.

(** Internal helper for [lm_decide_join_base] and [lm_decide_widen_base]:
    applies [op] on two offsetmaps and drops the binding ([None]) if it
    reverts to the canonical default value. *)
Definition lm_decide_combine_base {V OM : Type}
  (dc : default_contents V)
  (om_op : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM)
  (o1 o2 : option OM) : option OM :=
  match dc with
  | DCBottom =>
      match o1, o2 with
      | Some x, Some y => Some (om_op x y)
      | Some x, None => Some x
      | None, Some y => Some y
      | None, None => None
      end
  | DCTop topv =>
      match o1, o2 with
      | Some x, Some y =>
          let r := om_op x y in
          if om_is_same_value r topv then None else Some r
      | _, _ => None
      end
  | DCConstant cv =>
      let canon r := if om_is_same_value r cv then None else Some r in
      match o1, o2 with
      | Some x, Some y => canon (om_op x y)
      | Some x, None => canon (om_op x default_om)
      | None, Some y => canon (om_op default_om y)
      | None, None => None
      end
  | DCOther =>
      let canon r := if om_equal r default_om then None else Some r in
      match o1, o2 with
      | Some x, Some y => canon (om_op x y)
      | Some x, None => canon (om_op x default_om)
      | None, Some y => canon (om_op default_om y)
      | None, None => None
      end
  end.

Definition lm_decide_join_base {V OM : Type}
  (dc : default_contents V)
  (om_join : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM)
  (o1 o2 : option OM) : option OM :=
  lm_decide_combine_base dc om_join om_is_same_value om_equal default_om o1 o2.

Definition lm_decide_widen_base {V OM : Type}
  (dc : default_contents V)
  (om_widen : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM)
  (o1 o2 : option OM) : option OM :=
  lm_decide_combine_base dc om_widen om_is_same_value om_equal default_om o1 o2.

Definition lm_decide_is_included_base {V OM : Type}
  (dc : default_contents V)
  (om_is_included : OM -> OM -> bool)
  (default_om : OM)
  (o1 o2 : option OM) : bool :=
  match o1, o2 with
  | None, None => true
  | Some x, Some y => om_is_included x y
  | None, Some y =>
      match dc with
      | DCBottom => true
      | DCTop _ | DCConstant _ | DCOther => om_is_included default_om y
      end
  | Some x, None =>
      match dc with
      | DCTop _ => true
      | DCBottom | DCConstant _ | DCOther => om_is_included x default_om
      end
  end.

Definition lm_decide_narrow_base {V OM : Type}
  (dc : default_contents V)
  (om_narrow : OM -> OM -> option OM)
  (om_equal : OM -> OM -> bool)
  (default_om : OM)
  (o1 o2 : option OM) : lm_narrow_decision OM :=
  let narrow_canon x y :=
    match om_narrow x y with
    | None => LMNBottom
    | Some r => if om_equal r default_om then LMNNone else LMNSome r
    end in
  match dc with
  | DCBottom =>
      match o1, o2 with
      | Some x, Some y => narrow_canon x y
      | _, _ => LMNNone
      end
  | DCTop _ =>
      match o1, o2 with
      | Some x, Some y =>
          match om_narrow x y with
          | None => LMNBottom
          | Some r => LMNSome r
          end
      | Some x, None => LMNSome x
      | None, Some y => LMNSome y
      | None, None => LMNNone
      end
  | DCConstant _ | DCOther =>
      match o1, o2 with
      | Some x, Some y => narrow_canon x y
      | Some x, None => narrow_canon x default_om
      | None, Some y => narrow_canon default_om y
      | None, None => LMNNone
      end
  end.

(** Canonical per-base [M.add] decision ([lmap.ml:92-105]). *)
Definition lm_add_base_step {V OM : Type}
  (dc : default_contents V)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM)
  (om : OM) : lm_update_action OM :=
  match dc with
  | DCBottom => LMSet om
  | DCTop topv => if om_is_same_value om topv then LMRemove else LMSet om
  | DCConstant cv => if om_is_same_value om cv then LMRemove else LMSet om
  | DCOther => if om_equal om default_om then LMRemove else LMSet om
  end.

Definition lm_remove_base_step {M : Type} (m_remove : M -> M)
  (st : lmap_state M) : lmap_state M :=
  match st with
  | LMBottom => LMBottom
  | LMTop => LMTop
  | LMMap m => LMMap (m_remove m)
  end.

Definition lm_filter_base_step {M : Type} (m_filter : M -> M)
  (st : lmap_state M) : lmap_state M :=
  match st with
  | LMBottom => LMBottom
  | LMTop => LMTop
  | LMMap m => LMMap (m_filter m)
  end.

(** Per-base accumulation step for [M.find] ([lmap.ml:171-202]). *)
Definition lm_or_bottom_join {A : Type} (join : A -> A -> A) (x y : or_bottom A) : or_bottom A :=
  match x, y with
  | Bottom, r | r, Bottom => r
  | Value a, Value b => Value (join a b)
  end.

Definition lm_find_step {V OM : Type}
  (v_join : V -> V -> V)
  (find_om : OM -> or_bottom V)
  (base_om : or_bottom OM)
  (acc : or_bottom V) : or_bottom V :=
  match base_om with
  | Bottom => acc
  | Value om => lm_or_bottom_join v_join (find_om om) acc
  end.

(** Per-base accumulation step for [M.copy_offsetmap] ([lmap.ml:519-532]). *)
Definition lm_copy_offsetmap_step {OM : Type}
  (om_join : OM -> OM -> OM)
  (copy_slice : OM -> or_bottom OM)
  (base_om : or_bottom OM)
  (acc : or_bottom OM) : or_bottom OM :=
  match base_om with
  | Bottom => acc
  | Value om => lm_or_bottom_join om_join acc (copy_slice om)
  end.

(** Per-base accumulation step for [M.add_binding] ([lmap.ml:131-168]):
    enforces strong updates ONLY when [exact && loc_card01], tracks
    [had_non_bottom] ONLY when [update_om] returns [Value], and emits
    [LMKeep] when the offsetmap did not change. *)
Definition lm_add_binding_step {OM : Type}
  (exact : bool) (loc_card01 : bool)
  (om_equal : OM -> OM -> bool)
  (update_om : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM)
  (had_nb : bool) : bool * lm_update_action OM :=
  let exact_eff := exact && loc_card01 in
  match base_om with
  | Bottom => (had_nb, LMKeep)
  | Value om =>
      match update_om exact_eff om with
      | Bottom => (had_nb, LMKeep)
      | Value om' => (true, if om_equal om om' then LMKeep else LMSet om')
      end
  end.

(** Per-base accumulation step for [M.paste_offsetmap] ([lmap.ml:471-513]).
    FIXES UPSTREAM BUG [lmap.ml:491]: sets [had_non_bottom = true] ONLY when
    [paste_slice] yields [Value om_new], never before inspecting the result;
    also handles 0-bit pastes without turning reachable states to bottom. *)
Definition lm_paste_offsetmap_step {OM : Type}
  (exact : bool) (loc_card01 : bool) (size : Z)
  (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM)
  (had_nb : bool) : bool * lm_update_action OM :=
  if size <=? 0 then (true, LMKeep)
  else
    let exact_eff := exact && loc_card01 in
    match base_om with
    | Bottom => (had_nb, LMKeep)
    | Value om_dst =>
        match paste_slice exact_eff om_dst with
        | Bottom => (had_nb, LMKeep)
        | Value om_new => (true, if om_equal om_dst om_new then LMKeep else LMSet om_new)
        end
    end.

(** Finalization of [add_binding] / [paste_offsetmap] fold over [lmap_state]. *)
Definition lm_finalize_binding {M : Type} (had_nb : bool) (m : M) : lmap_state M :=
  if had_nb then LMMap m else LMBottom.

(** ========================================================================= *)
(** Section 4: Parametric semantic soundness theorems                         *)
(** ========================================================================= *)

(** Abstract concretization of [lmap_state M] given a map concretization
    [gamma_m : M -> S -> Prop]. *)
Definition gamma_lmap_state {M S : Type} (gamma_m : M -> S -> Prop)
  (st : lmap_state M) (s : S) : Prop :=
  match st with
  | LMBottom => False
  | LMTop => True
  | LMMap m => gamma_m m s
  end.

(** Semantic interpretation of an optional map binding [o : option OM]:
    [Some om] means [om], [None] means [default_om]. *)
Definition opt_om_val {OM : Type} (default_om : OM) (o : option OM) : OM :=
  match o with
  | Some om => om
  | None => default_om
  end.

Theorem lm_is_top_spec : forall M (st : lmap_state M),
  lm_is_top st = true <-> st = LMTop.
Proof.
  intros M [| | m]; simpl; split; intros H; try reflexivity; discriminate.
Qed.

Theorem lm_is_bottom_spec : forall M (st : lmap_state M),
  lm_is_bottom st = true <-> st = LMBottom.
Proof.
  intros M [| | m]; simpl; split; intros H; try reflexivity; discriminate.
Qed.

Theorem lm_is_reachable_spec : forall M (st : lmap_state M),
  lm_is_reachable st = true <-> st <> LMBottom.
Proof.
  intros M [| | m]; simpl.
  - split; [discriminate | intros H; exfalso; apply H; reflexivity].
  - split; [intros _ E; discriminate | intros _; reflexivity].
  - split; [intros _ E; discriminate | intros _; reflexivity].
Qed.

Theorem lm_is_empty_map_spec : forall M (m_is_empty : M -> bool) (st : lmap_state M),
  lm_is_empty_map m_is_empty st = true <->
  exists m, st = LMMap m /\ m_is_empty m = true.
Proof.
  intros M m_is_empty [| | m]; simpl; split.
  - discriminate.
  - intros [m [E _]]. discriminate.
  - discriminate.
  - intros [m [E _]]. discriminate.
  - intros H. exists m. split; [reflexivity | exact H].
  - intros [m' [E H]]. inversion E; subst. exact H.
Qed.

Theorem lm_join_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_equal : M -> M -> bool) (m_join : M -> M -> M) s1 s2 s,
  (forall m1 m2, m_equal m1 m2 = true -> forall x, gamma_m m2 x -> gamma_m m1 x) ->
  (forall m1 m2 x, gamma_m m1 x \/ gamma_m m2 x -> gamma_m (m_join m1 m2) x) ->
  (gamma_lmap_state gamma_m s1 s \/ gamma_lmap_state gamma_m s2 s) ->
  gamma_lmap_state gamma_m (lm_join_top_bot m_equal m_join s1 s2) s.
Proof.
  intros M S gamma_m m_equal m_join [| | m1] [| | m2] s Heq Hjoin H; simpl in *;
    try tauto.
  destruct (m_equal m1 m2) eqn:E.
  - destruct H as [H | H]; [exact H | exact (Heq m1 m2 E s H)].
  - apply Hjoin. exact H.
Qed.

Theorem lm_is_included_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_is_included : M -> M -> bool) s1 s2 s,
  (forall m1 m2, m_is_included m1 m2 = true -> forall x, gamma_m m1 x -> gamma_m m2 x) ->
  lm_is_included_top_bot m_is_included s1 s2 = true ->
  gamma_lmap_state gamma_m s1 s ->
  gamma_lmap_state gamma_m s2 s.
Proof.
  intros M S gamma_m m_is_included [| | m1] [| | m2] s Hincl H G; simpl in *;
    try contradiction; try discriminate; try exact I.
  exact (Hincl m1 m2 H s G).
Qed.

Theorem lm_narrow_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_equal : M -> M -> bool) (m_narrow : M -> M -> option M) s1 s2 s,
  (forall m1 m2 x, gamma_m m1 x -> gamma_m m2 x ->
     exists m, m_narrow m1 m2 = Some m /\ gamma_m m x) ->
  gamma_lmap_state gamma_m s1 s ->
  gamma_lmap_state gamma_m s2 s ->
  gamma_lmap_state gamma_m (lm_narrow_top_bot m_equal m_narrow s1 s2) s.
Proof.
  intros M S gamma_m m_equal m_narrow [| | m1] [| | m2] s Hnar G1 G2; simpl in *;
    try contradiction; try exact G1; try exact G2.
  destruct (m_equal m1 m2); [exact G1 |].
  destruct (Hnar m1 m2 s G1 G2) as [m [Hm Gm]]. rewrite Hm. exact Gm.
Qed.

Theorem lm_widen_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_widen : M -> M -> M) s1 s2 s,
  (forall m1 m2 x, gamma_m m1 x \/ gamma_m m2 x -> gamma_m (m_widen m1 m2) x) ->
  (gamma_lmap_state gamma_m s1 s \/ gamma_lmap_state gamma_m s2 s) ->
  gamma_lmap_state gamma_m (lm_widen_top_bot m_widen s1 s2) s.
Proof.
  intros M S gamma_m m_widen [| | m1] [| | m2] s Hw H; simpl in *; try tauto.
  apply Hw. exact H.
Qed.

Theorem lm_merge_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_merge : M -> M -> M) into t s1 s2 s,
  (forall m1 m2, gamma_m m1 s1 -> gamma_m m2 s2 -> gamma_m (m_merge m1 m2) s) ->
  gamma_lmap_state gamma_m into s1 ->
  gamma_lmap_state gamma_m t s2 ->
  gamma_lmap_state gamma_m (lm_merge_top_bot m_merge into t) s.
Proof.
  intros M S gamma_m m_merge [| | m1] [| | m2] s1 s2 s Hm G1 G2; simpl in *;
    try contradiction; try exact I.
  exact (Hm m1 m2 G1 G2).
Qed.

Theorem lm_find_base_or_default_sound : forall M OM B (gamma_m : M -> B -> Prop)
  (gamma_om : OM -> B -> Prop) (m_find_opt : M -> option OM) (default_om : or_bottom OM) st b,
  (forall m x, gamma_m m x ->
     match m_find_opt m with
     | Some om => gamma_om om x
     | None => match default_om with Bottom => False | Value d => gamma_om d x end
     end) ->
  gamma_lmap_state gamma_m st b ->
  match lm_find_base_or_default m_find_opt default_om st with
  | LMLBottom => False
  | LMLTop => True
  | LMLValue om => gamma_om om b
  end.
Proof.
  intros M OM B gamma_m gamma_om m_find_opt default_om [| | m] b Hfind G; simpl in *;
    try contradiction; try exact I.
  specialize (Hfind m b G).
  destruct (m_find_opt m) as [om |]; [exact Hfind |].
  destruct default_om as [| d]; exact Hfind.
Qed.

(** Soundness of [lm_decide_combine_base] (covers both join and widen) for all
    four [default_contents] modes. *)
Theorem lm_decide_combine_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : default_contents V)
  (om_op : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y \/ gamma_om b y -> gamma_om (om_op a b) y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | DCBottom => forall y, ~ gamma_om default_om y
   | DCTop topv =>
       (forall y, gamma_om default_om y) /\
       (forall r, om_is_same_value r topv = true -> forall y, gamma_om r y -> gamma_om default_om y)
   | DCConstant cv =>
       forall r, om_is_same_value r cv = true -> forall y, gamma_om r y -> gamma_om default_om y
   | DCOther => True
   end) ->
  (gamma_om (opt_om_val default_om o1) x \/ gamma_om (opt_om_val default_om o2) x) ->
  gamma_om (opt_om_val default_om (lm_decide_combine_base dc om_op om_is_same_value om_equal default_om o1 o2)) x.
Proof.
  intros V OM B gamma_om dc om_op om_is_same_value om_equal default_om o1 o2 x Hop Heq Hdc H.
  destruct dc as [| topv | cv |]; simpl in *.
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + apply Hop. exact H.
    + destruct H as [H | H]; [exact H | exfalso; exact (Hdc x H)].
    + destruct H as [H | H]; [exfalso; exact (Hdc x H) | exact H].
    + destruct H as [H | H]; exfalso; exact (Hdc x H).
  - destruct Hdc as [Htop Hsame].
    destruct o1 as [a |], o2 as [b |]; simpl in *; try exact (Htop x).
    destruct (om_is_same_value (om_op a b) topv) eqn:Es; simpl.
    + exact (Htop x).
    + apply Hop. exact H.
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + destruct (om_is_same_value (om_op a b) cv) eqn:Es; simpl;
        [apply (Hdc _ Es); apply Hop; exact H | apply Hop; exact H].
    + destruct (om_is_same_value (om_op a default_om) cv) eqn:Es; simpl;
        [apply (Hdc _ Es); apply Hop; exact H | apply Hop; exact H].
    + destruct (om_is_same_value (om_op default_om b) cv) eqn:Es; simpl;
        [apply (Hdc _ Es); apply Hop; exact H | apply Hop; exact H].
    + destruct H as [H | H]; exact H.
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + destruct (om_equal (om_op a b) default_om) eqn:Es; simpl;
        [apply (Heq _ _ x Es); apply Hop; exact H | apply Hop; exact H].
    + destruct (om_equal (om_op a default_om) default_om) eqn:Es; simpl;
        [apply (Heq _ _ x Es); apply Hop; exact H | apply Hop; exact H].
    + destruct (om_equal (om_op default_om b) default_om) eqn:Es; simpl;
        [apply (Heq _ _ x Es); apply Hop; exact H | apply Hop; exact H].
    + destruct H as [H | H]; exact H.
Qed.

Theorem lm_decide_join_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : default_contents V)
  (om_join : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y \/ gamma_om b y -> gamma_om (om_join a b) y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | DCBottom => forall y, ~ gamma_om default_om y
   | DCTop topv =>
       (forall y, gamma_om default_om y) /\
       (forall r, om_is_same_value r topv = true -> forall y, gamma_om r y -> gamma_om default_om y)
   | DCConstant cv =>
       forall r, om_is_same_value r cv = true -> forall y, gamma_om r y -> gamma_om default_om y
   | DCOther => True
   end) ->
  (gamma_om (opt_om_val default_om o1) x \/ gamma_om (opt_om_val default_om o2) x) ->
  gamma_om (opt_om_val default_om (lm_decide_join_base dc om_join om_is_same_value om_equal default_om o1 o2)) x.
Proof. exact lm_decide_combine_base_sound. Qed.

Theorem lm_decide_widen_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : default_contents V)
  (om_widen : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y \/ gamma_om b y -> gamma_om (om_widen a b) y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | DCBottom => forall y, ~ gamma_om default_om y
   | DCTop topv =>
       (forall y, gamma_om default_om y) /\
       (forall r, om_is_same_value r topv = true -> forall y, gamma_om r y -> gamma_om default_om y)
   | DCConstant cv =>
       forall r, om_is_same_value r cv = true -> forall y, gamma_om r y -> gamma_om default_om y
   | DCOther => True
   end) ->
  (gamma_om (opt_om_val default_om o1) x \/ gamma_om (opt_om_val default_om o2) x) ->
  gamma_om (opt_om_val default_om (lm_decide_widen_base dc om_widen om_is_same_value om_equal default_om o1 o2)) x.
Proof. exact lm_decide_combine_base_sound. Qed.

Theorem lm_decide_is_included_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : default_contents V)
  (om_is_included : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b, om_is_included a b = true -> forall y, gamma_om a y -> gamma_om b y) ->
  (match dc with
   | DCBottom => forall y, ~ gamma_om default_om y
   | DCTop _ => forall y, gamma_om default_om y
   | DCConstant _ | DCOther => True
   end) ->
  lm_decide_is_included_base dc om_is_included default_om o1 o2 = true ->
  gamma_om (opt_om_val default_om o1) x ->
  gamma_om (opt_om_val default_om o2) x.
Proof.
  intros V OM B gamma_om dc om_is_included default_om o1 o2 x Hincl Hdc H G.
  destruct o1 as [a |], o2 as [b |]; simpl in *.
  - exact (Hincl a b H x G).
  - destruct dc; [exact (Hincl a default_om H x G) | exact (Hdc x) |
                  exact (Hincl a default_om H x G) | exact (Hincl a default_om H x G)].
  - destruct dc; [exfalso; exact (Hdc x G) | exact (Hincl default_om b H x G) |
                  exact (Hincl default_om b H x G) | exact (Hincl default_om b H x G)].
  - exact G.
Qed.

Theorem lm_decide_narrow_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : default_contents V)
  (om_narrow : OM -> OM -> option OM)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y -> gamma_om b y ->
     exists r, om_narrow a b = Some r /\ gamma_om r y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | DCBottom => forall y, ~ gamma_om default_om y
   | DCTop _ => forall y, gamma_om default_om y
   | DCConstant _ | DCOther => True
   end) ->
  gamma_om (opt_om_val default_om o1) x ->
  gamma_om (opt_om_val default_om o2) x ->
  match lm_decide_narrow_base dc om_narrow om_equal default_om o1 o2 with
  | LMNBottom => False
  | LMNNone => gamma_om default_om x
  | LMNSome r => gamma_om r x
  end.
Proof.
  intros V OM B gamma_om dc om_narrow om_equal default_om o1 o2 x Hnar Heq Hdc G1 G2.
  destruct dc as [| topv | cv |]; simpl in *.
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + destruct (Hnar a b x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + exfalso. exact (Hdc x G2).
    + exfalso. exact (Hdc x G1).
    + exact G1.
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + destruct (Hnar a b x G1 G2) as [r [Hr Gr]]. rewrite Hr. exact Gr.
    + exact G1.
    + exact G2.
    + exact (Hdc x).
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + destruct (Hnar a b x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + destruct (Hnar a default_om x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + destruct (Hnar default_om b x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + exact G1.
  - destruct o1 as [a |], o2 as [b |]; simpl in *.
    + destruct (Hnar a b x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + destruct (Hnar a default_om x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + destruct (Hnar default_om b x G1 G2) as [r [Hr Gr]]. rewrite Hr.
      destruct (om_equal r default_om) eqn:Ee; [exact (Heq r default_om x Ee Gr) | exact Gr].
    + exact G1.
Qed.

Theorem lm_add_base_step_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : default_contents V)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (om : OM) (x : B),
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | DCTop v | DCConstant v =>
       forall r, om_is_same_value r v = true -> forall y, gamma_om r y -> gamma_om default_om y
   | DCBottom | DCOther => True
   end) ->
  gamma_om om x ->
  match lm_add_base_step dc om_is_same_value om_equal default_om om with
  | LMKeep => gamma_om om x
  | LMSet r => gamma_om r x
  | LMRemove => gamma_om default_om x
  end.
Proof.
  intros V OM B gamma_om dc om_is_same_value om_equal default_om om x Heq Hdc Gom.
  destruct dc as [| topv | cv |]; simpl in *.
  - exact Gom.
  - destruct (om_is_same_value om topv) eqn:Es; [exact (Hdc om Es x Gom) | exact Gom].
  - destruct (om_is_same_value om cv) eqn:Es; [exact (Hdc om Es x Gom) | exact Gom].
  - destruct (om_equal om default_om) eqn:Es; [exact (Heq om default_om x Es Gom) | exact Gom].
Qed.

Theorem lm_find_step_sound : forall V OM W B (gamma_v : V -> W -> Prop) (gamma_om : OM -> B -> Prop)
  (v_join : V -> V -> V) (find_om : OM -> or_bottom V)
  (base_om : or_bottom OM) (acc : or_bottom V) (b : B) (w : W),
  (forall v1 v2 x, gamma_v v1 x \/ gamma_v v2 x -> gamma_v (v_join v1 v2) x) ->
  (forall om, gamma_om om b ->
     exists v, find_om om = Value v /\ gamma_v v w) ->
  ((exists om, base_om = Value om /\ gamma_om om b) \/
   (exists v, acc = Value v /\ gamma_v v w)) ->
  exists v, lm_find_step v_join find_om base_om acc = Value v /\ gamma_v v w.
Proof.
  intros V OM W B gamma_v gamma_om v_join find_om base_om acc b w Hvj Hfind H.
  unfold lm_find_step.
  destruct H as [[om [Eom Gom]] | [v [Ev Gv]]].
  - rewrite Eom. destruct (Hfind om Gom) as [vf [Ef Gf]]. rewrite Ef.
    destruct acc as [| va]; simpl.
    + exists vf. split; [reflexivity | exact Gf].
    + exists (v_join vf va). split; [reflexivity | apply Hvj; left; exact Gf].
  - rewrite Ev. destruct base_om as [| om]; simpl.
    + exists v. split; [reflexivity | exact Gv].
    + destruct (find_om om) as [| vf]; simpl.
      * exists v. split; [reflexivity | exact Gv].
      * exists (v_join vf v). split; [reflexivity | apply Hvj; right; exact Gv].
Qed.

Theorem lm_copy_offsetmap_step_sound : forall OM B (gamma_om : OM -> B -> Prop)
  (om_join : OM -> OM -> OM) (copy_slice : OM -> or_bottom OM)
  (base_om : or_bottom OM) (acc : or_bottom OM) (b_src b_slice : B),
  (forall o1 o2 x, gamma_om o1 x \/ gamma_om o2 x -> gamma_om (om_join o1 o2) x) ->
  (forall om, gamma_om om b_src ->
     exists s, copy_slice om = Value s /\ gamma_om s b_slice) ->
  ((exists om, base_om = Value om /\ gamma_om om b_src) \/
   (exists s, acc = Value s /\ gamma_om s b_slice)) ->
  exists s, lm_copy_offsetmap_step om_join copy_slice base_om acc = Value s /\ gamma_om s b_slice.
Proof.
  intros OM B gamma_om om_join copy_slice base_om acc b_src b_slice Hoj Hcopy H.
  unfold lm_copy_offsetmap_step.
  destruct H as [[om [Eom Gom]] | [s [Es Gs]]].
  - rewrite Eom. destruct (Hcopy om Gom) as [sc [Ec Gc]]. rewrite Ec.
    destruct acc as [| sa]; simpl.
    + exists sc. split; [reflexivity | exact Gc].
    + exists (om_join sa sc). split; [reflexivity | apply Hoj; right; exact Gc].
  - rewrite Es. destruct base_om as [| om]; simpl.
    + exists s. split; [reflexivity | exact Gs].
    + destruct (copy_slice om) as [| sc]; simpl.
      * exists s. split; [reflexivity | exact Gs].
      * exists (om_join s sc). split; [reflexivity | apply Hoj; left; exact Gs].
Qed.

Theorem lm_add_binding_step_sound : forall OM B (gamma_om : OM -> B -> Prop)
  (exact loc_card01 : bool) (om_equal : OM -> OM -> bool)
  (update_om : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM) (had_nb : bool) (om : OM) (b_new : B),
  (forall o1 o2 y, om_equal o1 o2 = true -> gamma_om o2 y -> gamma_om o1 y) ->
  base_om = Value om ->
  (exists om', update_om (exact && loc_card01) om = Value om' /\ gamma_om om' b_new) ->
  exists act,
    lm_add_binding_step exact loc_card01 om_equal update_om base_om had_nb = (true, act) /\
    match act with
    | LMKeep => gamma_om om b_new
    | LMSet om' => gamma_om om' b_new
    | LMRemove => False
    end.
Proof.
  intros OM B gamma_om exact loc_card01 om_equal update_om base_om had_nb om b_new Heq Ebase Hupd.
  unfold lm_add_binding_step. rewrite Ebase.
  destruct Hupd as [om' [Eu Gu]]. rewrite Eu.
  destruct (om_equal om om') eqn:Ee.
  - exists LMKeep. split; [reflexivity | exact (Heq om om' b_new Ee Gu)].
  - exists (LMSet om'). split; [reflexivity | exact Gu].
Qed.

Theorem lm_paste_offsetmap_step_sound : forall OM B (gamma_om : OM -> B -> Prop)
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM) (had_nb : bool) (om_dst : OM) (b_new : B),
  (forall o1 o2 y, om_equal o1 o2 = true -> gamma_om o2 y -> gamma_om o1 y) ->
  0 < size ->
  base_om = Value om_dst ->
  (exists om_new, paste_slice (exact && loc_card01) om_dst = Value om_new /\ gamma_om om_new b_new) ->
  exists act,
    lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice base_om had_nb = (true, act) /\
    match act with
    | LMKeep => gamma_om om_dst b_new
    | LMSet om_new => gamma_om om_new b_new
    | LMRemove => False
    end.
Proof.
  intros OM B gamma_om exact loc_card01 size om_equal paste_slice base_om had_nb om_dst b_new
    Heq Hsz Ebase Hpst.
  unfold lm_paste_offsetmap_step.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Ebase.
  destruct Hpst as [om_new [Ep Gp]]. rewrite Ep.
  destruct (om_equal om_dst om_new) eqn:Ee.
  - exists LMKeep. split; [reflexivity | exact (Heq om_dst om_new b_new Ee Gp)].
  - exists (LMSet om_new). split; [reflexivity | exact Gp].
Qed.

(** Key precision guarantee fixing upstream bug [lmap.ml:491]: when
    [paste_slice] returns [Bottom] (e.g. every destination offset is
    out-of-bounds for a valid base), [lm_paste_offsetmap_step] preserves
    [had_nb = false] so [lm_finalize_binding] produces [LMBottom]. *)
Theorem lm_paste_offsetmap_step_oob_preserves_bottom : forall OM
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM) (om_dst : OM),
  0 < size ->
  paste_slice (exact && loc_card01) om_dst = Bottom ->
  lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice (Value om_dst) false =
  (false, LMKeep).
Proof.
  intros OM exact loc_card01 size om_equal paste_slice om_dst Hsz Hp.
  unfold lm_paste_offsetmap_step.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite Hp. reflexivity.
Qed.

Theorem lm_paste_offsetmap_step_size_nonpos : forall OM
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM) (base_om : or_bottom OM) (had_nb : bool),
  size <= 0 ->
  lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice base_om had_nb =
  (true, LMKeep).
Proof.
  intros OM exact loc_card01 size om_equal paste_slice base_om had_nb Hsz.
  unfold lm_paste_offsetmap_step.
  replace (size <=? 0) with true by (symmetry; apply Z.leb_le; exact Hsz).
  reflexivity.
Qed.

Theorem lm_finalize_binding_spec : forall M (had_nb : bool) (m : M),
  lm_finalize_binding had_nb m = if had_nb then LMMap m else LMBottom.
Proof. intros M [] m; reflexivity. Qed.

Theorem lm_remove_base_step_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_remove : M -> M) (f_conc : S -> S) (st : lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_remove m) (f_conc x)) ->
  gamma_lmap_state gamma_m st s ->
  gamma_lmap_state gamma_m (lm_remove_base_step m_remove st) (f_conc s).
Proof.
  intros M S gamma_m m_remove f_conc [| | m] s Hrem Hs; simpl in *;
    try contradiction; try exact I.
  exact (Hrem m s Hs).
Qed.

Theorem lm_filter_base_step_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_filter : M -> M) (f_conc : S -> S) (st : lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_filter m) (f_conc x)) ->
  gamma_lmap_state gamma_m st s ->
  gamma_lmap_state gamma_m (lm_filter_base_step m_filter st) (f_conc s).
Proof.
  intros M S gamma_m m_filter f_conc [| | m] s Hflt Hs; simpl in *;
    try contradiction; try exact I.
  exact (Hflt m s Hs).
Qed.

(** ========================================================================= *)
(** Section 5: Instantiation to [ModelVerified.LmapModel] ([Cvalue.Model])    *)
(** ========================================================================= *)

Definition model_to_lmap_state (st : model) : lmap_state (list (base_id * offsetmap)) :=
  match st with
  | MBottom => LMBottom
  | MTop => LMTop
  | MMap m => LMMap m
  end.

Definition lmap_state_to_model (st : lmap_state (list (base_id * offsetmap))) : model :=
  match st with
  | LMBottom => MBottom
  | LMTop => MTop
  | LMMap m => MMap m
  end.

Theorem model_lmap_state_join_compat : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  (gamma_model env le st1 cs \/ gamma_model env le st2 cs) ->
  gamma_model env le
    (lmap_state_to_model
       (lm_join_top_bot (fun _ _ => false) (mm_combine env om_join)
          (model_to_lmap_state st1) (model_to_lmap_state st2))) cs.
Proof.
  intros env le [| | m1] [| | m2] cs Hw1 Hw2 [H | H]; simpl in *;
    try contradiction; try exact I; try exact H.
  - exact (m_join_sound_l env le (MMap m1) (MMap m2) cs Hw1 Hw2 H).
  - exact (m_join_sound_r env le (MMap m1) (MMap m2) cs Hw1 Hw2 H).
Qed.

Theorem model_lmap_state_merge_compat : forall env le into t cs1 cs2 cs,
  wf_model env into -> wf_model env t ->
  gamma_model env le into cs1 -> gamma_model env le t cs2 ->
  (forall b, match t with
             | MMap mt => am_find b mt <> None ->
                 cs_live cs b = cs_live cs2 b /\ forall p, cs_mem cs b p = cs_mem cs2 b p
             | _ => True
             end) ->
  (forall b, match t with
             | MMap mt => am_find b mt = None ->
                 cs_live cs b = cs_live cs1 b /\ forall p, cs_mem cs b p = cs_mem cs1 b p
             | _ => True
             end) ->
  gamma_model env le
    (lmap_state_to_model
       (lm_merge_top_bot
          (am_merge (fun _ _ o2 => Some o2) (fun _ o1 => Some o1) (fun _ o2 => Some o2))
          (model_to_lmap_state into) (model_to_lmap_state t))) cs.
Proof.
  intros env le [| | m1] [| | m2] cs1 cs2 cs Hw1 Hw2 G1 G2 Hbound Hunbound;
    simpl in *; try contradiction; try exact I.
  exact (m_merge_sound_frame env le m1 m2 cs1 cs2 cs Hw1 Hw2 G1 G2 Hbound Hunbound).
Qed.
