(** * NegativeWitnesses: formal refutations of the Frama-C 34.0~beta defects
    catalogued by the Engine_core differential probe, paired with proofs
    that the corrected operation satisfies the very same specification.

    Each defect [bug_<stem>] is modelled by a small Rocq function that
    mirrors the Frama-C algorithm (file:line cited), and comes with theorems
    stated against ONE specification predicate:
    - [refute_buggy_<stem>] (or [refute_buggy_<stem>_<variant>]): the buggy
      model violates the specification on a concrete witness input;
    - [fixed_<stem>[_<variant>]_satisfies_spec]: the corrected operation
      satisfies it, for every input (universally quantified).

    The machine-readable list below (one [WITNESS] line per defect of
    [known_bugs] in engine-verified/diff/diff_report.json, one
    [PRECONDITION] line per entry of [documented_preconditions] that has a
    theorem here) is read by verify.sh, which checks it against
    diff_report.json in both directions and builds the [negative_witnesses]
    section of rocq_report.json.

    WITNESS bug_alarmset_combine_noncanonical diff=bug_alarmset_combine_noncanonical
    WITNESS bug_stale_status_after_tuning_revert diff=bug_stale_status_after_tuning_revert
    PRECONDITION precond_alarmset_combine_inconsistent diff=precond_alarmset_combine_inconsistent

    Defects:
      1. [bug_alarmset_combine_noncanonical] (plugins/eva/src/alarmset.ml
         lines 112-132 [merge], 145-153 [combine], 65-74 [equal] and
         [is_empty]; precision; reproduced live on Frama-C 34.0~beta through
         the Alarmset API): with [~combine:true] a binding present in one
         map only is returned as is, without the normalisation [return]
         that drops a binding equal to the default status of the result.
         [combine (set a True all) none] is [Just {a -> True}]: every alarm
         has status [True], yet [is_empty] and [equal none] answer [false].
         Part 1 transcribes [merge], [combine], [is_empty] and [equal] on
         the alarm maps of [EngineTypes]; the corrected operation is the
         verified [AlarmsetSpec.as_combine].
      2. [bug_stale_status_after_tuning_revert] (kernel; soundness;
         reproduced live on Frama-C 34.0~beta with the command line of
         diff_report.json).  Part 2 is an abstract model of the LIKELY
         CAUSE, which was identified by reading the kernel sources and the
         [-kernel-msg-key emitter:clear,prop-status:emit] traces of the
         reproducer; it is NOT confirmed by a patch of Frama-C.  The source
         lines cited in Part 2 are those of a local Frama-C checkout (HEAD
         6c188cdf51, a development branch on top of upstream master), not
         compared with the 34.0~beta sources.  The corrected table of
         Part 2 is a model as well (the same table keyed by the immutable
         identity of the emitter): Engine_core itself is a pure function of
         the program and the abstract state and keeps no property status
         table, so there is no verified Engine_core operation to compare
         with for this defect.

    Documented precondition (not a defect, not counted as one):
      - [precond_alarmset_combine_inconsistent] (alarmset.ml lines 145-153):
        [combine] aborts ([Self.fatal]) when the two maps bind one alarm to
        [True] and to [False]; the verified [as_combine] is total and
        answers [Unknown] for that alarm. *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes AlarmsetSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: [bug_alarmset_combine_noncanonical] (alarmset.ml)                 *)
(** ========================================================================= *)

(** [return] of [merge] (alarmset.ml:120-123): in a closed map ([Just]) a
    binding to [True] is dropped, in an open map ([AllBut]) a binding to
    [Unknown] is dropped. *)
Definition fc_return (closed : bool) (p : alarm_status) : option alarm_status :=
  if closed then match p with STTrue => None | _ => Some p end
  else match p with STUnknown => None | _ => Some p end.

(** The decision of [merge] for one key when the status comes from
    [merge_status]: the outer [None] drops the binding, [Some None] records
    that [merge_status] raised [Inconsistent] at this key. *)
Definition fc_cell (closed : bool) (r : option alarm_status) : option (option alarm_status) :=
  match r with
  | None => Some None
  | Some p =>
      match fc_return closed p with
      | None => None
      | Some q => Some (Some q)
      end
  end.

(** Propagation of the exception: [None] as soon as one key raised. *)
Fixpoint fc_collect (m : list (Z * option alarm_status)) : option (list (Z * alarm_status)) :=
  match m with
  | [] => Some []
  | (_, None) :: _ => None
  | (k, Some s) :: r =>
      match fc_collect r with
      | Some l => Some ((k, s) :: l)
      | None => None
      end
  end.

(** Frama-C [Alarmset.merge ~combine merge_status s1 s2] (alarmset.ml
    lines 112-132).  [merge_status] returns [None] where the OCaml function
    raises [Inconsistent]; the result is [None] when it raised (or when the
    merged default is [False], the [assert false] of line 118).  With
    [combine = true] the one-sided cases are [Some p]: the binding is kept
    WITHOUT going through [return] (lines 126-127). *)
Definition fc_merge (combine : bool)
  (merge_status : alarm_status -> alarm_status -> option alarm_status)
  (s1 s2 : alarmset) : option alarmset :=
  let d1 := as_default s1 in
  let d2 := as_default s2 in
  match merge_status d1 d2 with
  | None => None
  | Some STFalse => None
  | Some d =>
      let closed := status_eqb d STTrue in
      let m :=
        am_merge
          (fun _ p1 p2 => fc_cell closed (merge_status p1 p2))
          (fun _ p => if combine then Some (Some p) else fc_cell closed (merge_status p d2))
          (fun _ p => if combine then Some (Some p) else fc_cell closed (merge_status d1 p))
          (as_get s1) (as_get s2) in
      match fc_collect m with
      | None => None
      | Some l => Some (if closed then ASJust l else ASAllBut l)
      end
  end.

(** Frama-C [Alarmset.combine] (alarmset.ml:145-153): [merge ~combine:true
    intersect], where [intersect] is [Status.inter] raising [Inconsistent]
    ([AlarmsetSpec.as_status_narrow]).  [None] is the [Self.fatal] of line
    151. *)
Definition buggy_combine (s1 s2 : alarmset) : option alarmset :=
  fc_merge true as_status_narrow s1 s2.

(** Frama-C [Alarmset.equal] (alarmset.ml:65-68): structural equality of
    the maps ([M.equal Status.equal]) under the same constructor.
    [Alarmset.is_empty] (lines 72-74) is [AlarmsetSpec.as_is_empty], its
    literal mirror: both functions are the same in Frama-C and in the
    verified development; only [combine] differs. *)
Fixpoint fc_map_equal (m n : list (Z * alarm_status)) : bool :=
  match m, n with
  | [], [] => true
  | (k1, s1) :: r1, (k2, s2) :: r2 =>
      Z.eqb k1 k2 && status_eqb s1 s2 && fc_map_equal r1 r2
  | _, _ => false
  end.

Definition fc_equal (a b : alarmset) : bool :=
  match a, b with
  | ASJust m, ASJust n => fc_map_equal m n
  | ASAllBut m, ASAllBut n => fc_map_equal m n
  | _, _ => false
  end.

Lemma fc_map_equal_spec : forall m n, fc_map_equal m n = true <-> m = n.
Proof.
  induction m as [| [k1 s1] r1 IH]; intros [| [k2 s2] r2]; simpl.
  - split; reflexivity.
  - split; intro H; discriminate H.
  - split; intro H; discriminate H.
  - rewrite !andb_true_iff, Z.eqb_eq, status_eqb_spec, IH. split.
    + intros [[-> ->] ->]. reflexivity.
    + intros H. inversion H; subst. repeat split.
Qed.

Lemma fc_equal_spec : forall a b, fc_equal a b = true <-> a = b.
Proof.
  intros [m | m] [n | n]; simpl.
  - rewrite fc_map_equal_spec. split; [intros ->; reflexivity | intros H; inversion H; reflexivity].
  - split; intro H; discriminate H.
  - split; intro H; discriminate H.
  - rewrite fc_map_equal_spec. split; [intros ->; reflexivity | intros H; inversion H; reflexivity].
Qed.

(** Specification (alarmset.mli:56-57, "Is there an assertion with a non
    True status ?"): on the result of [combine], [is_empty] answers [true]
    exactly when every alarm has status [True]. *)
Definition combine_is_empty_spec (combine : alarmset -> alarmset -> option alarmset) : Prop :=
  forall a b r, wf_alarmset a -> wf_alarmset b -> combine a b = Some r ->
    (as_is_empty r = true <-> forall k, as_find k r = STTrue).

(** ... and [equal] against a canonical set answers [true] exactly when
    both sets give the same status to every alarm. *)
Definition combine_equal_spec (combine : alarmset -> alarmset -> option alarmset) : Prop :=
  forall a b r c, wf_alarmset a -> wf_alarmset b -> wf_alarmset c -> combine a b = Some r ->
    (fc_equal r c = true <-> forall k, as_find k r = as_find k c).

(** The ONE specification of [combine] used by the refutation and by the
    theorem on the corrected operation: [is_empty] and [equal] on a result
    of [combine] agree with the statuses given by [find]. *)
Definition combine_status_spec (combine : alarmset -> alarmset -> option alarmset) : Prop :=
  combine_is_empty_spec combine /\ combine_equal_spec combine.

(** Witness of diff_report.json: [a] is [Alarms.Division_by_zero] at site
    3 (key 48); the operands are [set a True all] and [none]. *)
Definition w_key : Z := alarm_key AKDivisionByZero 3.

Definition w_open : alarmset := as_set w_key STTrue as_all.

Lemma w_open_wf : wf_alarmset w_open.
Proof. apply as_set_wf. exact as_all_wf. Qed.

Lemma w_buggy_result : buggy_combine w_open as_none = Some (ASJust [(48, STTrue)]).
Proof. vm_compute. reflexivity. Qed.

Lemma w_buggy_result_all_true : forall k, as_find k (ASJust [(48, STTrue)]) = STTrue.
Proof.
  intros k. unfold as_find. cbn [as_get as_default am_find].
  destruct (Z.eqb 48 k); [reflexivity |]. destruct (Z.ltb k 48); reflexivity.
Qed.

(** The buggy [combine] on the witness: the result binds key 48 to its
    default status, every alarm has status [True], and still [is_empty]
    and [equal none] answer [false]; the result is not canonical. *)
Theorem buggy_alarmset_combine_noncanonical_witness :
  buggy_combine w_open as_none = Some (ASJust [(48, STTrue)]) /\
  (forall k, as_find k (ASJust [(48, STTrue)]) = STTrue) /\
  as_is_empty (ASJust [(48, STTrue)]) = false /\
  fc_equal (ASJust [(48, STTrue)]) as_none = false /\
  ~ wf_alarmset (ASJust [(48, STTrue)]).
Proof.
  split; [exact w_buggy_result |]. split; [exact w_buggy_result_all_true |].
  split; [reflexivity |]. split; [reflexivity |].
  intros [_ Hf]. inversion Hf as [| x l Hx _]; subst. apply Hx. reflexivity.
Qed.

Theorem refute_buggy_alarmset_combine_noncanonical_is_empty :
  ~ combine_is_empty_spec buggy_combine.
Proof.
  intros H.
  destruct (H w_open as_none _ w_open_wf as_none_wf w_buggy_result) as [_ H1].
  specialize (H1 w_buggy_result_all_true). discriminate H1.
Qed.

Theorem refute_buggy_alarmset_combine_noncanonical_equal :
  ~ combine_equal_spec buggy_combine.
Proof.
  intros H.
  destruct (H w_open as_none _ as_none w_open_wf as_none_wf as_none_wf w_buggy_result)
    as [_ H1].
  assert (E : fc_equal (ASJust [(48, STTrue)]) as_none = true).
  { apply H1. intros k. rewrite w_buggy_result_all_true. reflexivity. }
  discriminate E.
Qed.

Theorem refute_buggy_alarmset_combine_noncanonical :
  ~ combine_status_spec buggy_combine.
Proof.
  intros [H _]. exact (refute_buggy_alarmset_combine_noncanonical_is_empty H).
Qed.

(** The verified [as_combine] (total) satisfies the specification for all
    canonical operands. *)
Theorem fixed_alarmset_combine_noncanonical_satisfies_spec :
  combine_status_spec (fun a b => Some (as_combine a b)).
Proof.
  split.
  - intros a b r Wa Wb E. inversion E; subst r.
    pose proof (as_combine_wf a b Wa Wb) as Wr. split.
    + intros H k. apply (proj1 (as_is_empty_spec _ Wr)) in H. rewrite H. apply as_none_find.
    + intros H. apply (proj2 (as_is_empty_spec _ Wr)).
      apply as_ext; [exact Wr | exact as_none_wf |]. intros k. rewrite H. reflexivity.
  - intros a b r c Wa Wb Wc E. inversion E; subst r.
    pose proof (as_combine_wf a b Wa Wb) as Wr. rewrite fc_equal_spec. split.
    + intros ->. reflexivity.
    + intros H. apply as_ext; assumption.
Qed.

(** On the witness the verified [as_combine] returns [none]. *)
Theorem fixed_alarmset_combine_noncanonical_witness :
  as_combine w_open as_none = as_none /\
  as_is_empty (as_combine w_open as_none) = true /\
  fc_equal (as_combine w_open as_none) as_none = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Documented precondition [precond_alarmset_combine_inconsistent]: on
    [combine (set a False none) (set a True all)] the transcription of
    Frama-C's [combine] aborts, the verified [as_combine] is total and
    answers [Unknown] for the alarm (sound for every interpretation:
    [AlarmsetSpec.as_combine_sound]). *)
Theorem precond_alarmset_combine_inconsistent_total :
  buggy_combine (as_set w_key STFalse as_none) (as_set w_key STTrue as_all) = None /\
  as_combine (as_set w_key STFalse as_none) (as_set w_key STTrue as_all) =
    ASJust [(48, STUnknown)].
Proof. split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** Part 2: [bug_stale_status_after_tuning_revert] (kernel, abstract model)   *)
(** ========================================================================= *)

(** What the model keeps of the kernel (local checkout, see the header):

    - src/kernel/services/plugin_entry_points/emitter.ml:96-128: a usable
      emitter is a record with an immutable [u_id] and the MUTABLE fields
      [used] and [version]; [Usable_emitter.equal] is physical equality
      and [Usable_emitter.hash] hashes [u_id] only.
    - emitter.ml:266-295 ([update_parameter]) and 334-346
      ([register_tuning_parameter]): when a tuning parameter changes, the
      usable emitter that already had this value is REUSED if there is
      one, otherwise a new one is created; in both cases its version
      becomes the version of the current emitter plus one (when the
      current emitter was used), and it becomes the current emitter.
    - src/kernel/services/ast_data/property_status.ml:63-65: the statuses
      of a property are stored in a hash table keyed by
      [Emitter_with_properties], whose [equal] is [Usable_emitter.equal]
      but whose [hash] is the STRUCTURAL hash of the usable emitter
      record ([Caml_hashtbl.hash x.emitter]), which reads [version].
    - property_status.ml:449 emits with [Hashtbl.replace]; emitter.ml
      (functor [Make_table], function [clear]) removes, when a correctness
      parameter changes, every binding found by ITERATING the table, with
      [Hashtbl.remove]: [replace] and [remove] look for the key in the
      bucket given by its CURRENT hash, iteration sees every binding.

    Model: a binding remembers the bucket it was stored in.  With the
    structural hash the bucket of a binding is the version its emitter
    had when the binding was stored; [replace] and [remove] only reach
    the bucket of the current version.  With the identity hash (the fix
    suggested by the model: hash [u_id], as [Usable_emitter.hash] does)
    the bucket never changes.

    Simplifications: one emitter name (Eva) with one tuning parameter and
    one correctness parameter; [used] is taken to be true at every tuning
    change (each configuration of the reproducer runs an analysis); the
    rule keeping the strongest of two statuses of one emitter
    (property_status.ml:493-500) is not modelled, an emission replaces
    the reachable binding; hypotheses and consolidation are not modelled,
    [visible] lists every status bound to the property; a bucket is
    identified with a hash value (collisions modulo the size of the table
    and rehashing on resize are not modelled). *)

Inductive prop_status : Type :=
| PSValidUnreachable   (* emitted for an assertion in dead code *)
| PSDontKnow.          (* "assertion got status unknown" *)

Record st_entry : Type := mk_entry {
  se_uid : Z;          (* identity of the usable emitter (immutable) *)
  se_bucket : Z;       (* hash of the emitter when the binding was stored *)
  se_prop : Z;         (* the property *)
  se_status : prop_status
}.

Inductive kevent : Type :=
| KAnalysis (emits : list (Z * prop_status))  (* the current emitter emits statuses *)
| KTuning (value : Z)                         (* the tuning setting takes this value *)
| KCorrectness.                               (* a correctness setting changes *)

Record kernel : Type := mk_kernel {
  k_reg : list (Z * Z);   (* (tuning value, uid) of every usable emitter *)
  k_ver : Z -> Z;         (* current version of each usable emitter *)
  k_cur : Z;              (* uid of the current usable emitter *)
  k_next : Z;             (* next fresh uid *)
  k_tbl : list st_entry   (* the status table, most recent binding first *)
}.

(** The hash of a usable emitter, given the current versions. *)
Definition hash_policy : Type := (Z -> Z) -> Z -> Z.

(** [Caml_hashtbl.hash x.emitter]: depends on the mutable version. *)
Definition structural_hash : hash_policy := fun ver u => ver u.

(** A hash of the immutable identity only (constant per emitter; the
    emitter itself is compared through [se_uid]). *)
Definition identity_hash : hash_policy := fun _ _ => 0.

Definition same_binding (u b p : Z) (e : st_entry) : bool :=
  (se_uid e =? u) && (se_bucket e =? b) && (se_prop e =? p).

(** [Hashtbl.replace]: the binding of the same emitter and property is
    replaced when it lies in the bucket of the current hash; otherwise a
    new binding is added and the old one stays. *)
Definition tbl_replace (h : hash_policy) (ver : Z -> Z) (u : Z) (tbl : list st_entry)
  (ps : Z * prop_status) : list st_entry :=
  mk_entry u (h ver u) (fst ps) (snd ps)
    :: filter (fun e => negb (same_binding u (h ver u) (fst ps) e)) tbl.

(** Clearing on a correctness change: every binding is visited, and
    [Hashtbl.remove] is called with its key; only the bindings lying in
    the bucket of the current hash of their emitter are removed. *)
Definition tbl_clear (h : hash_policy) (ver : Z -> Z) (tbl : list st_entry) : list st_entry :=
  filter (fun e => negb (se_bucket e =? h ver (se_uid e))) tbl.

Fixpoint reg_find (value : Z) (reg : list (Z * Z)) : option Z :=
  match reg with
  | [] => None
  | (v, u) :: r => if v =? value then Some u else reg_find value r
  end.

Definition kstep (h : hash_policy) (k : kernel) (ev : kevent) : kernel :=
  match ev with
  | KAnalysis emits =>
      mk_kernel (k_reg k) (k_ver k) (k_cur k) (k_next k)
        (fold_left (tbl_replace h (k_ver k) (k_cur k)) emits (k_tbl k))
  | KTuning value =>
      let v := k_ver k (k_cur k) + 1 in
      match reg_find value (k_reg k) with
      | Some u =>
          mk_kernel (k_reg k) (fun x => if x =? u then v else k_ver k x) u (k_next k) (k_tbl k)
      | None =>
          let u := k_next k in
          mk_kernel ((value, u) :: k_reg k) (fun x => if x =? u then v else k_ver k x)
            u (u + 1) (k_tbl k)
      end
  | KCorrectness =>
      mk_kernel (k_reg k) (k_ver k) (k_cur k) (k_next k) (tbl_clear h (k_ver k) (k_tbl k))
  end.

(** Initially: one usable emitter (uid 1, version 1) for the tuning value
    0, and no status. *)
Definition k_init : kernel := mk_kernel [(0, 1)] (fun _ => 1) 1 2 [].

Definition krun (h : hash_policy) (evs : list kevent) : kernel :=
  fold_left (kstep h) evs k_init.

(** The statuses a report shows for a property: every binding (reports
    iterate over the table). *)
Definition visible (k : kernel) (p : Z) : list prop_status :=
  map se_status (filter (fun e => se_prop e =? p) (k_tbl k)).

Definition emitted_in (evs : list kevent) (p : Z) (s : prop_status) : Prop :=
  exists emits, In (KAnalysis emits) evs /\ In (p, s) emits.

(** Specification: after a correctness change, the statuses visible for a
    property are among those emitted after the change (no status emitted
    before the change is visible any more). *)
Definition status_fresh_spec (h : hash_policy) : Prop :=
  forall pre post p s,
    In s (visible (krun h (pre ++ KCorrectness :: post)) p) -> emitted_in post p s.

(** The reproducer of diff_report.json:
      frama-c -eva -main m1 f.c -then -eva-slevel 40 -then -eva-slevel 0
              -then -main m2 -then -report
    Property 15 is the assertion of line 15: dead code from [m1]
    (analyses 1 to 3), reached with an unknown status from [m2]. *)
Definition repro_pre : list kevent :=
  [ KAnalysis [(15, PSValidUnreachable)];   (* -main m1, slevel 0 *)
    KTuning 40;                             (* -then -eva-slevel 40 *)
    KAnalysis [(15, PSValidUnreachable)];
    KTuning 0;                              (* -then -eva-slevel 0: revert *)
    KAnalysis [(15, PSValidUnreachable)] ].

Definition repro_post : list kevent :=
  [ KAnalysis [(15, PSDontKnow)] ].         (* -then -main m2 *)

Definition repro_trace : list kevent := repro_pre ++ KCorrectness :: repro_post.

(** With the structural hash, the binding stored by analysis 1 (emitter 1
    at version 1) survives: the emitter is reused at version 3, its old
    binding is neither replaced nor cleared, and the report shows the
    stale status next to the fresh one, attributed to the emitter whose
    version now reads 3 ("By Eva (v3)" in the Frama-C output). *)
Theorem buggy_stale_status_after_tuning_revert_witness :
  k_tbl (krun structural_hash repro_trace) =
    [mk_entry 1 3 15 PSDontKnow; mk_entry 1 1 15 PSValidUnreachable] /\
  visible (krun structural_hash repro_trace) 15 = [PSDontKnow; PSValidUnreachable] /\
  k_cur (krun structural_hash repro_trace) = 1 /\
  k_ver (krun structural_hash repro_trace) 1 = 3.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem refute_buggy_stale_status_after_tuning_revert :
  ~ status_fresh_spec structural_hash.
Proof.
  intros H.
  destruct (H repro_pre repro_post 15 PSValidUnreachable) as [emits [Hin Hp]].
  - change (In PSValidUnreachable (visible (krun structural_hash repro_trace) 15)).
    rewrite (proj1 (proj2 buggy_stale_status_after_tuning_revert_witness)).
    right. left. reflexivity.
  - destruct Hin as [E | []]. inversion E; subst emits.
    destruct Hp as [E2 | []]. discriminate E2.
Qed.

(** Without the tuning round trip the structural hash is harmless (the
    "expected" run of diff_report.json): the defect needs the reuse of a
    renumbered emitter. *)
Theorem buggy_stale_status_without_revert_is_fresh :
  visible (krun structural_hash
             (KAnalysis [(15, PSValidUnreachable)] :: KCorrectness :: repro_post)) 15 =
    [PSDontKnow].
Proof. vm_compute. reflexivity. Qed.

Lemma tbl_replace_in : forall h ver u tbl ps e,
  In e (tbl_replace h ver u tbl ps) ->
  (se_prop e = fst ps /\ se_status e = snd ps /\ se_bucket e = h ver u) \/ In e tbl.
Proof.
  intros h ver u tbl ps e [E | H].
  - left. subst e. repeat split.
  - right. apply filter_In in H. exact (proj1 H).
Qed.

Lemma fold_replace_in : forall h ver u emits tbl e,
  In e (fold_left (tbl_replace h ver u) emits tbl) ->
  (In (se_prop e, se_status e) emits /\ se_bucket e = h ver u) \/ In e tbl.
Proof.
  intros h ver u emits. induction emits as [| ps r IH]; intros tbl e H; simpl in H.
  - right. exact H.
  - apply IH in H. destruct H as [[H1 H2] | H].
    + left. split; [right; exact H1 | exact H2].
    + apply tbl_replace_in in H. destruct H as [(Hp & Hs & Hb) | H].
      * left. split; [| exact Hb]. left. destruct ps as [p s]. simpl in Hp, Hs.
        rewrite Hp, Hs. reflexivity.
      * right. exact H.
Qed.

(** A step only adds bindings emitted by this step. *)
Lemma kstep_tbl_in : forall h k ev e,
  In e (k_tbl (kstep h k ev)) ->
  In e (k_tbl k) \/ exists emits, ev = KAnalysis emits /\ In (se_prop e, se_status e) emits.
Proof.
  intros h k [emits | value |] e H; simpl in H.
  - apply fold_replace_in in H. destruct H as [[H _] | H].
    + right. exists emits. split; [reflexivity | exact H].
    + left. exact H.
  - left. destruct (reg_find value (k_reg k)); exact H.
  - left. unfold tbl_clear in H. apply filter_In in H. exact (proj1 H).
Qed.

Lemma krun_tbl_in : forall h evs k e,
  In e (k_tbl (fold_left (kstep h) evs k)) ->
  In e (k_tbl k) \/ emitted_in evs (se_prop e) (se_status e).
Proof.
  intros h evs. induction evs as [| ev r IH]; intros k e H; simpl in H.
  - left. exact H.
  - apply IH in H. destruct H as [H | [emits [Hi Hp]]].
    + apply kstep_tbl_in in H. destruct H as [H | [emits [E Hp]]].
      * left. exact H.
      * right. exists emits. split; [left; exact E | exact Hp].
    + right. exists emits. split; [right; exact Hi | exact Hp].
Qed.

(** With the identity hash every binding lies in bucket 0. *)
Lemma kstep_identity_bucket : forall k ev,
  (forall e, In e (k_tbl k) -> se_bucket e = 0) ->
  forall e, In e (k_tbl (kstep identity_hash k ev)) -> se_bucket e = 0.
Proof.
  intros k [emits | value |] Hk e H; simpl in H.
  - apply fold_replace_in in H. destruct H as [[_ H] | H]; [exact H | exact (Hk e H)].
  - destruct (reg_find value (k_reg k)); exact (Hk e H).
  - unfold tbl_clear in H. apply filter_In in H. exact (Hk e (proj1 H)).
Qed.

Lemma krun_identity_bucket : forall evs k,
  (forall e, In e (k_tbl k) -> se_bucket e = 0) ->
  forall e, In e (k_tbl (fold_left (kstep identity_hash) evs k)) -> se_bucket e = 0.
Proof.
  induction evs as [| ev r IH]; intros k Hk; simpl.
  - exact Hk.
  - apply IH. apply kstep_identity_bucket. exact Hk.
Qed.

Lemma filter_none : forall (A : Type) (f : A -> bool) (l : list A),
  (forall x, In x l -> f x = false) -> filter f l = [].
Proof.
  intros A f l. induction l as [| a r IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H a (or_introl eq_refl)). apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

(** ... so a correctness change empties the table. *)
Lemma kstep_identity_clear : forall k,
  (forall e, In e (k_tbl k) -> se_bucket e = 0) ->
  k_tbl (kstep identity_hash k KCorrectness) = [].
Proof.
  intros k Hk. simpl. unfold tbl_clear. apply filter_none. intros e He.
  unfold identity_hash. rewrite (Hk e He). reflexivity.
Qed.

Lemma krun_split : forall h pre ev post,
  krun h (pre ++ ev :: post) = fold_left (kstep h) post (kstep h (krun h pre) ev).
Proof. intros h pre ev post. unfold krun. rewrite fold_left_app. reflexivity. Qed.

(** The table keyed by the immutable identity of the emitter satisfies the
    specification, for every sequence of analyses, tuning changes and
    correctness changes. *)
Theorem fixed_stale_status_after_tuning_revert_satisfies_spec :
  status_fresh_spec identity_hash.
Proof.
  intros pre post p s H. unfold visible in H. apply in_map_iff in H.
  destruct H as [e [Es He]]. apply filter_In in He. destruct He as [He Hp].
  apply Z.eqb_eq in Hp. rewrite krun_split in He. apply krun_tbl_in in He.
  destruct He as [He | He].
  - rewrite kstep_identity_clear in He; [destruct He |].
    unfold krun. apply krun_identity_bucket. intros e0 H0. destruct H0.
  - rewrite <- Hp, <- Es. exact He.
Qed.

(** On the reproducer the corrected table shows exactly the fresh status
    (so the specification is not met by dropping every status). *)
Theorem fixed_stale_status_after_tuning_revert_witness :
  visible (krun identity_hash repro_trace) 15 = [PSDontKnow] /\
  k_tbl (krun identity_hash repro_trace) = [mk_entry 1 0 15 PSDontKnow].
Proof. split; vm_compute; reflexivity. Qed.
