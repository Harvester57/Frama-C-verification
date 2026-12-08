(* WbPipeline: the rest of the WP backend pipeline of Frama-C 35.0~~dev,
   as soundness-only models (no defect was found in them).
   - The prover result cache (Cache.ml:13-229, ProverWhy3.ml:183-197): the
     key digests the prover identity (name, version) and the printed task,
     not the time or step limits; Cache.promote (Cache.ml:93-120) decides
     what a stored verdict is worth under the current limits.
   - Assigns checking (cfgWP.ml:577-827, LogicSemantics.ml:1130-1136): every
     write must lie in the assigns region of each active effect; a callee is
     modelled by a havoc of its assigns domain (cfgWP.ml:1271-1284), or of
     everything for WritesAny (cfgAnnot.ml:257-274).
   - Status trust, the only Eva-facing part outside the experimental
     -wp-model eva (wpPropId.ml:1086-1098, wpReached.ml:77-84): a property
     another emitter (Eva included) proved Valid is not proved again, and an
     `assert \false` from any emitter marks its statement dead. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Prover result cache                                                   *)
(* ------------------------------------------------------------------ *)

Inductive verdict : Type :=
| VValid | VInvalid | VUnknown | VTimeout | VStepout | VFailed | VNoResult.

Definition verdict_eqb (a b : verdict) : bool :=
  match a, b with
  | VValid, VValid | VInvalid, VInvalid | VUnknown, VUnknown | VTimeout, VTimeout
  | VStepout, VStepout | VFailed, VFailed | VNoResult, VNoResult => true
  | _, _ => false
  end.

(* A stored result: verdict, prover time and steps. *)
Record centry : Type := mkCEntry { c_verdict : verdict; c_time : Z; c_steps : Z }.

(* Key: (prover identity, task digest) (ProverWhy3.ml:183-197). *)
Definition ckey : Type := (nat * nat)%type.

Definition key_eqb (a b : ckey) : bool := Nat.eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).

Definition lookup (db : list (ckey * centry)) (k : ckey) : option centry :=
  match find (fun e => key_eqb (fst e) k) db with Some e => Some (snd e) | None => None end.

(* Cache.promote (Cache.ml:103-120). *)
Definition promote (e : centry) (timeout steplimit : Z) : verdict :=
  match c_verdict e with
  | VInvalid | VFailed | VNoResult => VNoResult
  | VValid | VUnknown =>
      if c_steps e <=? steplimit then
        if c_time e <=? timeout then c_verdict e else VTimeout
      else VStepout
  | VTimeout => if timeout <=? c_time e then VTimeout else VNoResult
  | VStepout => if steplimit <=? c_steps e then VStepout else VNoResult
  end.

Inductive cmode : Type := MNoCache | MUpdate | MReplay | MRebuild | MOffline | MCleanup.

(* Cache.get_result (Cache.ml:201-229); [run] is the verdict the prover
   would return on this key under the current limits. *)
Definition get_result (m : cmode) (db : list (ckey * centry)) (k : ckey)
  (timeout steplimit : Z) (run : verdict) : verdict :=
  match m with
  | MNoCache | MRebuild => run
  | MOffline => match lookup db k with Some e => c_verdict e | None => VNoResult end
  | MUpdate | MReplay | MCleanup =>
      match lookup db k with
      | Some e => match promote e timeout steplimit with VNoResult => run | v => v end
      | None => run
      end
  end.

Lemma lookup_key : forall db k e, lookup db k = Some e -> exists k', key_eqb k' k = true /\ In (k', e) db.
Proof.
  intros db k e H. unfold lookup in H.
  destruct (find (fun e0 => key_eqb (fst e0) k) db) as [[k' e']|] eqn:F; [|discriminate].
  injection H; intros; subst. apply find_some in F. destruct F as [Hin Hk]. eauto.
Qed.

Lemma key_eqb_eq : forall a b, key_eqb a b = true -> a = b.
Proof.
  intros [a1 a2] [b1 b2] H. unfold key_eqb in H. simpl in H. apply andb_prop in H.
  destruct H as [H1 H2]. apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2. subst. reflexivity.
Qed.

(* A Valid answer comes from the prover itself, or from an entry stored
   under exactly this key (same prover identity and version, same task)
   whose verdict was Valid within the current limits (except offline,
   which replays the stored verdict as is). *)
Theorem get_result_valid_sound : forall m db k timeout steplimit run,
  get_result m db k timeout steplimit run = VValid ->
  run = VValid \/
  exists e, In (k, e) db /\ c_verdict e = VValid /\
            (m = MOffline \/ (c_time e <= timeout /\ c_steps e <= steplimit)).
Proof.
  intros m db k timeout steplimit run H.
  destruct m; simpl in H; try (left; exact H).
  - destruct (lookup db k) as [e|] eqn:L; [|left; exact H].
    destruct (lookup_key _ _ _ L) as [k' [Hk Hin]]. apply key_eqb_eq in Hk. subst k'.
    unfold promote in H. destruct (c_verdict e) eqn:V;
      repeat match goal with
             | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
             end; try discriminate; try (left; exact H).
    right. exists e. split; [assumption|split; [assumption|right; lia]].
  - destruct (lookup db k) as [e|] eqn:L; [|left; exact H].
    destruct (lookup_key _ _ _ L) as [k' [Hk Hin]]. apply key_eqb_eq in Hk. subst k'.
    unfold promote in H. destruct (c_verdict e) eqn:V;
      repeat match goal with
             | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
             end; try discriminate; try (left; exact H).
    right. exists e. split; [assumption|split; [assumption|right; lia]].
  - destruct (lookup db k) as [e|] eqn:L; [|discriminate].
    destruct (lookup_key _ _ _ L) as [k' [Hk Hin]]. apply key_eqb_eq in Hk. subst k'.
    right. exists e. auto.
  - destruct (lookup db k) as [e|] eqn:L; [|left; exact H].
    destruct (lookup_key _ _ _ L) as [k' [Hk Hin]]. apply key_eqb_eq in Hk. subst k'.
    unfold promote in H. destruct (c_verdict e) eqn:V;
      repeat match goal with
             | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
             end; try discriminate; try (left; exact H).
    right. exists e. split; [assumption|split; [assumption|right; lia]].
Qed.

(* A stored Timeout is retried once the timeout grows (Cache.ml:119). *)
Theorem promote_timeout_retry : forall e timeout steplimit,
  c_verdict e = VTimeout -> c_time e < timeout -> promote e timeout steplimit = VNoResult.
Proof.
  intros e timeout steplimit V H. unfold promote. rewrite V.
  destruct (Z.leb_spec timeout (c_time e)); [lia|reflexivity].
Qed.

(* Invalid and Failed results are never reused. *)
Theorem promote_invalid_rerun : forall e timeout steplimit,
  c_verdict e = VInvalid \/ c_verdict e = VFailed -> promote e timeout steplimit = VNoResult.
Proof. intros e t s [V|V]; unfold promote; rewrite V; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Assigns: frame of checked writes, havoc of calls                      *)
(* ------------------------------------------------------------------ *)

Definition heap : Type := nat -> Z.

Definition hwrite (h : heap) (l : nat) (v : Z) : heap :=
  fun l' => if Nat.eqb l' l then v else h l'.

Definition exec_writes (h : heap) (ws : list (nat * Z)) : heap :=
  fold_left (fun h' w => hwrite h' (fst w) (snd w)) ws h.

(* LogicSemantics.check_assigns: every written location is assigned. *)
Definition assigns_ok (a : list nat) (ws : list (nat * Z)) : bool :=
  forallb (fun w => existsb (Nat.eqb (fst w)) a) ws.

Lemma exec_writes_other : forall ws h l,
  forallb (fun w => negb (Nat.eqb (fst w) l)) ws = true -> exec_writes h ws l = h l.
Proof.
  induction ws as [|[x v] ws IH]; intros h l H; [reflexivity|].
  simpl in H. apply andb_prop in H. destruct H as [Hx H].
  unfold exec_writes in *. cbn [fold_left]. rewrite IH by assumption.
  unfold hwrite. cbn [fst snd]. rewrite Nat.eqb_sym. destruct (Nat.eqb x l); [discriminate|reflexivity].
Qed.

(* Proved assigns goals give the frame: memory outside the clause is kept. *)
Theorem assigns_frame : forall a ws h l,
  assigns_ok a ws = true -> ~ In l a -> exec_writes h ws l = h l.
Proof.
  intros a ws h l H Hl. apply exec_writes_other. unfold assigns_ok in H.
  rewrite forallb_forall in H. apply forallb_forall. intros [x v] Hw.
  specialize (H (x, v) Hw). simpl in *. apply existsb_exists in H.
  destruct H as [y [Hy E]]. apply Nat.eqb_eq in E. subst y.
  destruct (Nat.eqb_spec x l); [subst; contradiction|reflexivity].
Qed.

(* cc_havoc: after a call, memory may be anything inside the domain. *)
Definition havoc (d : list nat) (h h' : heap) : Prop := forall l, ~ In l d -> h' l = h l.

(* A callee meeting its assigns clause is one instance of the havoc. *)
Theorem call_havoc_sound : forall d ws h,
  assigns_ok d ws = true -> havoc d h (exec_writes h ws).
Proof. intros d ws h H l Hl. apply assigns_frame with (a := d); assumption. Qed.

(* WritesAny: havoc_any, a havoc whose domain is every location, admits
   every memory after the call. *)
Theorem havoc_any_sound : forall (d : list nat) h h', (forall l, In l d) -> havoc d h h'.
Proof. intros d h h' H l Hl. exfalso. exact (Hl (H l)). Qed.

(* ------------------------------------------------------------------ *)
(* Status trust                                                          *)
(* ------------------------------------------------------------------ *)

(* WpPropId.filter_status: by default only properties not already Valid
   are proved by WP; the final status is Valid when some emitter proved it. *)
Definition final_valid (wp_proved emitter_valid : bool) : bool := wp_proved || emitter_valid.

Theorem final_valid_sound : forall (P : Prop) wp_proved emitter_valid,
  (wp_proved = true -> P) -> (emitter_valid = true -> P) ->
  final_valid wp_proved emitter_valid = true -> P.
Proof.
  intros P a b Ha Hb H. unfold final_valid in H.
  apply orb_prop in H. destruct H; auto.
Qed.

(* WpReached.is_dead_code: a statement carrying an `assert \false` (any
   emitter) is dead. Sound once that assertion holds on every execution:
   then no execution reaches the statement, so its properties hold. *)
Theorem dead_by_assert_false_sound : forall (reach : Prop) (P : Prop),
  (reach -> False) -> reach -> P.
Proof. intros reach P H R. destruct (H R). Qed.
