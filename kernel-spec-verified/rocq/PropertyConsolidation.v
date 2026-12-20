(** * PropertyConsolidation: consolidation of property statuses

    Model of [src/kernel/services/ast_data/property_status.ml]
    (Frama-C 35.0~~dev, git 438c6df4c2), [statuses_by_call.ml] and the
    status maps of [plugins/report/src/{dump,classify}.ml].

    The rule functions are shared by both models:
    - [local_status]   : [strengthen], ml:247-311 (one emission per emitter);
    - [reduce]         : [reduce_hypothesis_status], ml:824-842;
    - [hconj_up]       : [hypotheses_conjunction], ml:851-894 (dead = valid);
    - [choose]         : [choose_best_emitter], ml:897-950;
    - [merge]          : [merge_hypotheses_and_local_status], ml:969-1046.

    [cons_up] is the upstream driver [memo_consolidated] (ml:1125-1235): the
    memo table is consulted first, then the visited set; a property met
    again on the current path is consolidated from its local status only
    ([consolidate_of_local_when_cycle], ml:1056: [True] -> [Considered_valid],
    hence [Valid] as a hypothesis), and every result, including those
    computed under that cycle assumption, is stored in the persistent memo
    that later queries reuse (ml:1130). It also keeps the local-conflict
    filter of ml:1002-1024 ([Invalid_but_dead] / [Valid_but_dead] when only
    one side of a conflict has valid hypotheses).

    [cons_v] is the verified consolidation: no memo, a property met again
    on the current path is [Unknown] (a cycle never justifies validity),
    dead hypotheses do not justify validity, and a local conflict whose only
    valid-hypothesis side is false is [Invalid] while one whose only
    valid-hypothesis side is true is [Valid] (never fabricating [*_but_dead]
    without an invalid hypothesis). Its soundness theorem
    [consolidation_sound] says that [Valid] / [Considered_valid] entail the
    property and [Invalid] its negation, for every truth assignment that
    makes the emitters and the admitted properties sound.

    Zero axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert Require Import Maps.
From KernelSpecVerified Require Import KernelSpecTypes.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Local status                                                              *)
(* ========================================================================= *)

Definition is_true_em (e : emission) : bool :=
  match em_status e with ETrue => true | _ => false end.

Definition is_false_em (e : emission) : bool :=
  match em_status e with EFalseIfReach | EFalseAndReach => true | _ => false end.

Definition is_far_em (e : emission) : bool :=
  match em_status e with EFalseAndReach => true | _ => false end.

Definition local_status (es : list emission) : lstatus :=
  match es with
  | [] => LNeverTried
  | _ :: _ =>
    let ts := filter is_true_em es in
    let fs := filter is_false_em es in
    match ts, fs with
    | _ :: _, _ :: _ => LInconsistent ts fs
    | _ :: _, [] => LBest ETrue ts
    | [], _ :: _ =>
      match filter is_far_em fs with
      | [] => LBest EFalseIfReach fs
      | fa => LBest EFalseAndReach fa
      end
    | [], [] => LBest EDontKnow es
    end
  end.

Definition em_list (l : lstatus) : list emission :=
  match l with
  | LNeverTried => []
  | LBest _ es => es
  | LInconsistent v i => v ++ i
  end.

(* ========================================================================= *)
(* Hypotheses                                                                *)
(* ========================================================================= *)

Definition reduce (s : cstatus) : hstat :=
  match s with
  | CConsideredValid | CValid => HValid
  | CInvalid => HInvalid
  | CInvalidButDead | CValidButDead | CUnknownButDead => HDead
  | _ => HUnknown
  end.

(** Upstream conjunction: a dead hypothesis counts as valid. *)
Definition hconj_up (a b : hstat) : hstat :=
  match a, b with
  | HInvalid, _ | _, HInvalid => HInvalid
  | HUnknown, _ | _, HUnknown => HUnknown
  | _, _ => HValid
  end.

(** Verified conjunction: only valid hypotheses justify validity. *)
Definition hconj_v (a b : hstat) : hstat :=
  match a, b with
  | HInvalid, _ | _, HInvalid => HInvalid
  | HValid, HValid => HValid
  | _, _ => HUnknown
  end.

Definition hvalidb (h : hstat) : bool := match h with HValid => true | _ => false end.

Definition choose (acc : hyps_status) (e : Z) (h : hstat) : hyps_status :=
  match acc, h with
  | HSInconsistent, _ => HSInconsistent
  | HSValid l, HValid => HSValid (l ++ [e])
  | HSValid _, HInvalid => HSInconsistent
  | HSValid l, _ => HSValid l
  | HSInvalid, HValid => HSInconsistent
  | HSInvalid, _ => HSInvalid
  | HSUnknown, HValid => HSValid [e]
  | HSUnknown, HInvalid => HSInvalid
  | HSUnknown, _ => HSUnknown
  end.

Definition hyps_of (res : list (emission * hstat)) : hyps_status :=
  fold_left (fun acc eh => choose acc (em_emitter (fst eh)) (snd eh)) res HSUnknown.

(** [fixd4 = false]: upstream ml:1002-1024; [true]: verified. *)
Definition merge (fixd4 : bool) (res : list (emission * hstat)) (l : lstatus) : cstatus :=
  match hyps_of res, l with
  | _, LNeverTried => CNeverTried
  | HSInconsistent, _ => CInconsistent
  | HSValid _, LBest EDontKnow _ => CUnknown
  | HSValid _, LBest ETrue _ => CValid
  | HSValid _, LBest _ _ => CInvalid
  | HSValid _, LInconsistent _ _ =>
    let vm := existsb (fun eh => is_true_em (fst eh) && hvalidb (snd eh)) res in
    let im := existsb (fun eh => is_false_em (fst eh) && hvalidb (snd eh)) res in
    if negb vm then (if fixd4 then CInvalid else CInvalidButDead)
    else if negb im then (if fixd4 then CValid else CValidButDead) else CInconsistent
  | HSInvalid, LBest ETrue _ => CValidButDead
  | HSInvalid, LBest EDontKnow _ => CUnknownButDead
  | HSInvalid, LBest _ _ => CInvalidButDead
  | HSInvalid, LInconsistent _ _ => CUnknownButDead
  | HSUnknown, LBest ETrue _ => CValidUnderHyp
  | HSUnknown, LBest EDontKnow _ => CUnknown
  | HSUnknown, LBest _ _ => CInvalidUnderHyp
  | HSUnknown, LInconsistent _ _ => CUnknown
  end.

(* ========================================================================= *)
(* Verified consolidation                                                    *)
(* ========================================================================= *)

Definition hyp_fold_v (hs : list hstat) : hstat := fold_left hconj_v hs HValid.

Fixpoint cons_v (db : pdb) (fuel : nat) (path : list Z) (p : Z) {struct fuel} : cstatus :=
  match fuel with
  | O => CUnknown
  | S f =>
    if existsb (Z.eqb p) path then CUnknown else
    let l := local_status (db_ems db p) in
    match db_kind db p, l with
    | KAdmitted, _ => CConsideredValid
    | KUnverifiable, LNeverTried => CConsideredValid
    | _, LNeverTried => CNeverTried
    | _, _ =>
      merge true
        (map (fun e => (e, hyp_fold_v (map (fun h => reduce (cons_v db f (p :: path) h)) (em_hyps e))))
             (em_list l))
        l
    end
  end.

(* ========================================================================= *)
(* Bounded synchronous iterative fixed-point consolidation (polynomial time) *)
(* ========================================================================= *)

Definition pos_of_Z (z : Z) : positive :=
  match z with
  | Z0 => xH
  | Zpos p => xO p
  | Zneg p => xI p
  end.

Lemma pos_of_Z_inj : forall a b : Z, pos_of_Z a = pos_of_Z b -> a = b.
Proof. intros [|a|a] [|b|b] H; simpl in H; congruence. Qed.

Fixpoint dedup_db_aux (seen : PTree.t unit) (db : pdb) : pdb :=
  match db with
  | [] => []
  | pe :: rest =>
    let k := pos_of_Z (pe_id pe) in
    match PTree.get k seen with
    | Some _ => dedup_db_aux seen rest
    | None => pe :: dedup_db_aux (PTree.set k tt seen) rest
    end
  end.

Definition dedup_db (db : pdb) : pdb :=
  dedup_db_aux (PTree.empty unit) db.

Definition cstatus_eqb (a b : cstatus) : bool :=
  match a, b with
  | CNeverTried, CNeverTried
  | CConsideredValid, CConsideredValid
  | CValid, CValid
  | CValidUnderHyp, CValidUnderHyp
  | CUnknown, CUnknown
  | CInvalid, CInvalid
  | CInvalidUnderHyp, CInvalidUnderHyp
  | CInvalidButDead, CInvalidButDead
  | CValidButDead, CValidButDead
  | CUnknownButDead, CUnknownButDead
  | CInconsistent, CInconsistent => true
  | _, _ => false
  end.

Lemma cstatus_eqb_eq : forall a b, cstatus_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; congruence. Qed.

Definition env_get (env : PTree.t cstatus) (p : Z) : cstatus :=
  match PTree.get (pos_of_Z p) env with
  | Some s => s
  | None => CUnknown
  end.

Definition step_entry (env : PTree.t cstatus) (pe : pentry) : cstatus :=
  let l := local_status (pe_ems pe) in
  match pe_kind pe, l with
  | KAdmitted, _ => CConsideredValid
  | KUnverifiable, LNeverTried => CConsideredValid
  | _, LNeverTried => CNeverTried
  | _, _ =>
    merge true
      (map (fun e =>
        (e, hyp_fold_v (map (fun h => reduce (env_get env h)) (em_hyps e))))
        (em_list l))
      l
  end.

Fixpoint step_all (entries : pdb) (prev : PTree.t cstatus)
    (next : PTree.t cstatus) (changed : bool)
    : PTree.t cstatus * bool :=
  match entries with
  | [] => (next, changed)
  | pe :: rest =>
    let s := step_entry prev pe in
    let old := env_get prev (pe_id pe) in
    let ch := changed || negb (cstatus_eqb old s) in
    step_all rest prev (PTree.set (pos_of_Z (pe_id pe)) s next) ch
  end.

Fixpoint iter_fix (fuel : nat) (entries : pdb) (env : PTree.t cstatus)
    : PTree.t cstatus :=
  match fuel with
  | O => env
  | S f =>
    let '(next, changed) := step_all entries env (PTree.empty cstatus) false in
    if changed then iter_fix f entries next else next
  end.

Definition consolidate_iter (db : pdb) (p : Z) : cstatus :=
  match db_find db p with
  | None => CNeverTried
  | Some _ =>
    let entries := dedup_db db in
    env_get (iter_fix (S (length entries)) entries (PTree.empty cstatus)) p
  end.

(** Default verified consolidation: bounded synchronous iterative fixed-point
    consolidation over [PTree], polynomial time in [|db|]. *)
Definition consolidate (db : pdb) (p : Z) : cstatus := consolidate_iter db p.

(* ========================================================================= *)
(* Upstream consolidation (memo + cycle assumption)                          *)
(* ========================================================================= *)

Definition memo := list (Z * cstatus).

Fixpoint mfind (m : memo) (p : Z) : option cstatus :=
  match m with
  | [] => None
  | (q, s) :: r => if Z.eqb q p then Some s else mfind r p
  end.

Definition cycle_status (db : pdb) (p : Z) : cstatus :=
  match local_status (db_ems db p) with
  | LNeverTried => CNeverTried
  | LBest ETrue _ => CConsideredValid
  | _ => CUnknown
  end.

Fixpoint cons_up (db : pdb) (fuel : nat) (path : list Z) (mm : memo) (p : Z) {struct fuel}
  : cstatus * memo :=
  match fuel with
  | O => (CUnknown, mm)
  | S f =>
    match mfind mm p with
    | Some s => (s, mm)
    | None =>
      if existsb (Z.eqb p) path then (cycle_status db p, (p, cycle_status db p) :: mm) else
      let l := local_status (db_ems db p) in
      match db_kind db p, l with
      | KAdmitted, _ => (CConsideredValid, (p, CConsideredValid) :: mm)
      | KUnverifiable, LNeverTried => (CConsideredValid, (p, CConsideredValid) :: mm)
      | _, LNeverTried => (CNeverTried, (p, CNeverTried) :: mm)
      | _, _ =>
        let fix go_h (hs : list Z) (acc : hstat) (m0 : memo) : hstat * memo :=
          match hs with
          | [] => (acc, m0)
          | h :: t =>
            let (s, m1) := cons_up db f (p :: path) m0 h in
            go_h t (hconj_up acc (reduce s)) m1
          end in
        let fix go_e (es : list emission) (m0 : memo) : list (emission * hstat) * memo :=
          match es with
          | [] => ([], m0)
          | e :: t =>
            let (h, m1) := go_h (em_hyps e) HValid m0 in
            let (r, m2) := go_e t m1 in
            ((e, h) :: r, m2)
          end in
        let (res, m') := go_e (em_list l) mm in
        let s := merge false res l in
        (s, (p, s) :: m')
      end
    end
  end.

(** Queries in [order] share the persistent memo ([Consolidated_status]),
    then [p] is queried. *)
Fixpoint query_up (db : pdb) (fuel : nat) (order : list Z) (mm : memo) : memo :=
  match order with
  | [] => mm
  | q :: r => query_up db fuel r (snd (cons_up db fuel [] mm q))
  end.

Definition consolidate_upstream (db : pdb) (order : list Z) (p : Z) : cstatus :=
  let fuel := S (length db) in
  fst (cons_up db fuel [] (query_up db fuel order []) p).

(* ========================================================================= *)
(* Report and call-site proxy                                                *)
(* ========================================================================= *)

(** [dump.ml:60-77] (identical in both models). *)
Definition dump (s : cstatus) : rtext :=
  match s with
  | CNeverTried | CUnknown => TDash
  | CConsideredValid => TExtern
  | CValid => TValid
  | CInvalid => TBug
  | CValidUnderHyp => TPartial
  | CInvalidUnderHyp => TAlarm
  | CInvalidButDead | CValidButDead | CUnknownButDead => TDead
  | CInconsistent => TUnsound
  end.

Definition max_cat (l : list rcat) : rcat :=
  fold_left (fun a c => if rsev a <? rsev c then c else a) l RProved.

(** [classify.ml:381-390, 446]: pending statuses are classified by their
    pending hypotheses ([pend], [RSkip] for an untried one). *)
Definition classify_base (s : cstatus) : rcat :=
  match s with
  | CConsideredValid | CValid | CInvalidButDead | CValidButDead | CUnknownButDead => RProved
  | CValidUnderHyp | CInvalidUnderHyp => RPending
  | CInvalid | CInconsistent => RInvalid
  | CUnknown => RReview
  | CNeverTried => RSkip
  end.

Definition classify_up (s : cstatus) (pend : list rcat) : rcat :=
  match classify_base s, pend with
  | RPending, _ :: _ => max_cat pend
  | c, _ => c
  end.

(** Verified: a status admitting a reachable violation is an error. *)
Definition classify_v (s : cstatus) (pend : list rcat) : rcat :=
  match s with
  | CInvalidUnderHyp => RInvalid
  | _ => classify_up s pend
  end.

(** [statuses_by_call.ml:106-124]: the callee precondition is the
    conjunction of its instances; upstream only at direct call sites, and
    vacuously [CValid] when no direct call sites are present. The verified
    proxy conjoins all call sites (direct and indirect) and conservatively
    returns [CUnknown] on an empty site list so an address-taken function
    with no known call sites is never marked [CValid] without justification. *)
Definition proxy (all_sites : bool) (sites : list callsite) : cstatus :=
  let used := if all_sites then sites else filter cs_direct sites in
  match used with
  | [] => if all_sites then CUnknown else CValid
  | _ :: _ =>
    match fold_left hconj_up (map (fun c => reduce (cs_status c)) used) HValid with
    | HValid => CValid
    | HInvalid => CInvalid
    | _ => CUnknown
    end
  end.

Definition proxy_up := proxy false.
Definition proxy_v := proxy true.

(* ========================================================================= *)
(* Lemmas on the rule functions                                              *)
(* ========================================================================= *)

Ltac ls_unfold H := unfold local_status, em_list in H; cbv beta iota zeta in H.

Lemma local_status_nil : forall es, local_status es = LNeverTried -> es = [].
Proof.
  intros [|e es] H; auto; ls_unfold H.
  destruct (filter is_true_em (e :: es)), (filter is_false_em (e :: es)); try discriminate.
  match type of H with context [filter is_far_em ?l] => destruct (filter is_far_em l) end;
    discriminate.
Qed.

Lemma em_list_in : forall es e, In e (em_list (local_status es)) -> In e es.
Proof.
  intros [|x es] e H; [contradiction|]; ls_unfold H.
  destruct (filter is_true_em (x :: es)) as [|t ts] eqn:T;
  destruct (filter is_false_em (x :: es)) as [|g gs] eqn:F; cbv beta iota in H.
  - exact H.
  - destruct (filter is_far_em (g :: gs)) as [|a r] eqn:FA; cbv beta iota in H.
    + rewrite <- F in H; apply filter_In in H; tauto.
    + rewrite <- FA in H; apply filter_In in H; destruct H as [H _].
      rewrite <- F in H; apply filter_In in H; tauto.
  - rewrite <- T in H; apply filter_In in H; tauto.
  - rewrite <- T, <- F in H; apply in_app_or in H; destruct H as [H|H];
      apply filter_In in H; tauto.
Qed.

(** Every emission of a local status other than [Dont_know] is a true or a
    false emission, and [LBest ETrue] / [LBest EFalse*] carry only true /
    false emissions. *)
Lemma em_list_kind : forall es e,
  In e (em_list (local_status es)) ->
  match local_status es with
  | LBest ETrue _ => is_true_em e = true
  | LBest EFalseIfReach _ | LBest EFalseAndReach _ => is_false_em e = true
  | LInconsistent _ _ => is_true_em e = true \/ is_false_em e = true
  | _ => True
  end.
Proof.
  intros [|x es] e H; [contradiction|]; ls_unfold H; unfold local_status; cbv beta iota zeta.
  destruct (filter is_true_em (x :: es)) as [|t ts] eqn:T;
  destruct (filter is_false_em (x :: es)) as [|g gs] eqn:F; cbv beta iota in *.
  - exact I.
  - destruct (filter is_far_em (g :: gs)) as [|a r] eqn:FA; cbv beta iota in *.
    + rewrite <- F in H; apply filter_In in H; tauto.
    + rewrite <- FA in H; apply filter_In in H; destruct H as [H _].
      rewrite <- F in H; apply filter_In in H; tauto.
  - rewrite <- T in H; apply filter_In in H; tauto.
  - rewrite <- T, <- F in H; apply in_app_or in H; destruct H as [H|H];
      apply filter_In in H; tauto.
Qed.

Lemma fold_hconj_v_valid : forall l a, fold_left hconj_v l a = HValid ->
  a = HValid /\ forall x, In x l -> x = HValid.
Proof.
  induction l as [|x l IH]; simpl; intros a H.
  - split; auto; intros _ [].
  - destruct (IH _ H) as [H1 H2].
    destruct a, x; simpl in H1; try discriminate.
    split; auto; intros y [<-|Hy]; auto.
Qed.

(** If the best-emitter fold ends in [HSValid], some emitter had valid
    hypotheses. *)
Lemma hyps_of_valid : forall res l, hyps_of res = HSValid l ->
  exists eh, In eh res /\ snd eh = HValid.
Proof.
  unfold hyps_of.
  assert (G : forall res acc l,
    fold_left (fun acc eh => choose acc (em_emitter (fst eh)) (snd eh)) res acc = HSValid l ->
    (exists l0, acc = HSValid l0) \/ exists eh, In eh res /\ snd eh = HValid).
  { induction res as [|eh res IH]; simpl; intros acc l H.
    - left; eauto.
    - destruct (IH _ _ H) as [[l0 E]|(x & Hx & Vx)].
      + destruct acc, (snd eh) eqn:S; simpl in E; try discriminate;
          first [ left; eexists; reflexivity | right; exists eh; auto ].
      + right; exists x; auto. }
  intros res l H; destruct (G res HSUnknown l H) as [[l0 E]|X]; [discriminate|exact X].
Qed.

(** If the best-emitter fold ends in [HSInvalid], some emitter had invalid
    hypotheses. *)
Lemma hyps_of_invalid : forall res, hyps_of res = HSInvalid ->
  exists eh, In eh res /\ snd eh = HInvalid.
Proof.
  unfold hyps_of.
  assert (G : forall res acc,
    fold_left (fun acc eh => choose acc (em_emitter (fst eh)) (snd eh)) res acc = HSInvalid ->
    acc = HSInvalid \/ exists eh, In eh res /\ snd eh = HInvalid).
  { induction res as [|eh res IH]; simpl; intros acc H.
    - left; exact H.
    - destruct (IH _ H) as [E|(x & Hx & Ix)].
      + destruct acc, (snd eh) eqn:S; simpl in E; try discriminate;
          first [ left; reflexivity | right; exists eh; auto ].
      + right; exists x; auto. }
  intros res H; destruct (G res HSUnknown H) as [E|X]; [discriminate|exact X].
Qed.

(** The per-emission results computed by [cons_v]. *)
Lemma in_res_map : forall (f : emission -> hstat) es eh,
  In eh (map (fun e => (e, f e)) es) -> In (fst eh) es /\ snd eh = f (fst eh).
Proof.
  intros f es eh H; apply in_map_iff in H; destruct H as (e & <- & He); simpl; auto.
Qed.

(** Shape of [merge true] results: [Valid] needs a true emission with valid
    hypotheses, [Invalid] a false one. *)
Lemma merge_valid : forall res es,
  (forall eh, In eh res -> In (fst eh) (em_list (local_status es))) ->
  merge true res (local_status es) = CValid ->
  exists eh, In eh res /\ snd eh = HValid /\ is_true_em (fst eh) = true.
Proof.
  intros res es Hin H; unfold merge in H.
  destruct (hyps_of res) eqn:HS; try (destruct (local_status es) as [|[]|]; discriminate).
  destruct (hyps_of_valid _ _ HS) as (eh & I & V).
  pose proof (em_list_kind es (fst eh) (Hin _ I)) as K.
  destruct (local_status es) as [|[] ? | ? ?]; try discriminate.
  - exists eh; auto.
  - destruct (existsb (fun eh => is_true_em (fst eh) && hvalidb (snd eh)) res) eqn:VM;
      simpl in H; [|discriminate].
    apply existsb_exists in VM; destruct VM as (eh' & I' & B).
    apply andb_true_iff in B; destruct B as [T V'].
    destruct (snd eh') eqn:S; simpl in V'; try discriminate.
    exists eh'; auto.
Qed.

Lemma merge_invalid : forall res es,
  (forall eh, In eh res -> In (fst eh) (em_list (local_status es))) ->
  merge true res (local_status es) = CInvalid ->
  exists eh, In eh res /\ snd eh = HValid /\ is_false_em (fst eh) = true.
Proof.
  intros res es Hin H; unfold merge in H.
  destruct (hyps_of res) eqn:HS; try (destruct (local_status es) as [|[]|]; discriminate).
  destruct (hyps_of_valid _ _ HS) as (eh & I & V).
  pose proof (em_list_kind es (fst eh) (Hin _ I)) as K.
  destruct (local_status es) as [|[] ? | ? ?]; try discriminate.
  - exists eh; auto.
  - exists eh; auto.
  - destruct (existsb (fun eh => is_true_em (fst eh) && hvalidb (snd eh)) res) eqn:VM;
      simpl in H; [destruct (negb _); discriminate|].
    exists eh; repeat split; auto.
    destruct K as [K|K]; auto.
    assert (C : existsb (fun eh => is_true_em (fst eh) && hvalidb (snd eh)) res = true).
    { apply existsb_exists; exists eh; rewrite K, V; auto. }
    congruence.
Qed.

(* ========================================================================= *)
(* Soundness                                                                 *)
(* ========================================================================= *)

Definition valid_like (s : cstatus) : bool :=
  match s with CValid | CConsideredValid => true | _ => false end.

Lemma valid_like_merge : forall b res l, valid_like (merge b res l) = true -> merge b res l = CValid.
Proof.
  intros b res l; unfold merge.
  destruct (hyps_of res); destruct l as [|[] ?|? ?]; simpl; try congruence;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; simpl; congruence.
Qed.

Section SOUNDNESS.

Variable db : pdb.
Variable tv : Z -> Prop.

(** Soundness of the emitters and of the admitted properties: a [True]
    emission entails the property from its hypotheses, a [False*] emission
    its negation (the reachability hypothesis of [False_if_reachable] is
    an explicit hypothesis), admitted and unverifiable-without-status
    properties hold. *)
Hypothesis emit_true_sound : forall p e, In e (db_ems db p) -> em_status e = ETrue ->
  (forall h, In h (em_hyps e) -> tv h) -> tv p.
Hypothesis emit_false_sound : forall p e, In e (db_ems db p) -> is_false_em e = true ->
  (forall h, In h (em_hyps e) -> tv h) -> ~ tv p.
Hypothesis admitted_hold : forall p, db_kind db p = KAdmitted -> tv p.
Hypothesis unverifiable_hold : forall p, db_kind db p = KUnverifiable -> db_ems db p = [] -> tv p.

Lemma reduce_valid : forall s, reduce s = HValid -> valid_like s = true.
Proof. intros []; simpl; congruence. Qed.

Theorem consolidation_sound : forall fuel path p,
  (valid_like (cons_v db fuel path p) = true -> tv p) /\
  (cons_v db fuel path p = CInvalid -> ~ tv p).
Proof.
  induction fuel as [|f IH]; intros path p; simpl; [split; discriminate|].
  destruct (existsb (Z.eqb p) path); [split; discriminate|].
  set (res := map _ _).
  assert (HR : forall eh, In eh res -> In (fst eh) (em_list (local_status (db_ems db p)))).
  { intros eh I; apply in_res_map in I; tauto. }
  assert (HH : forall eh, In eh res -> snd eh = HValid -> forall h, In h (em_hyps (fst eh)) -> tv h).
  { intros eh I V h Ih. apply in_res_map in I; destruct I as [_ E]; rewrite V in E.
    symmetry in E; apply fold_hconj_v_valid in E; destruct E as [_ E].
    assert (Rv : reduce (cons_v db f (p :: path) h) = HValid).
    { apply E, in_map_iff; eauto. }
    apply reduce_valid in Rv; exact (proj1 (IH (p :: path) h) Rv). }
  destruct (db_kind db p) eqn:K; destruct (local_status (db_ems db p)) eqn:L;
    try (rewrite <- L in HR).
  all: first
    [ split; [intros _; apply admitted_hold; exact K | intro V; discriminate V]
    | split; [intros _; apply unverifiable_hold; [exact K | apply local_status_nil; exact L]
             | intro V; discriminate V]
    | split; intro V; discriminate V
    | rewrite <- L; split; intro V;
      [ apply valid_like_merge in V;
        destruct (merge_valid _ _ HR V) as (eh & I & Hv & T);
        apply (emit_true_sound p (fst eh));
          [ apply em_list_in, HR, I
          | unfold is_true_em in T; destruct (em_status (fst eh)); congruence
          | apply (HH eh I Hv) ]
      | destruct (merge_invalid _ _ HR V) as (eh & I & Hv & Fe);
        apply (emit_false_sound p (fst eh)); [apply em_list_in, HR, I | exact Fe | apply (HH eh I Hv)] ] ].
Qed.

End SOUNDNESS.

(* ========================================================================= *)
(* Non-vacuity: justified properties are consolidated valid                  *)
(* ========================================================================= *)

(** A justification of height [n]: an admitted property, or a property all
    of whose emissions are [True] with justified hypotheses. *)
Inductive justified (db : pdb) : nat -> list Z -> Z -> Prop :=
  | J_admit : forall n path p,
      ~ In p path -> db_kind db p = KAdmitted -> justified db (S n) path p
  | J_true : forall n path p,
      ~ In p path -> db_kind db p <> KAdmitted -> db_ems db p <> [] ->
      (forall e, In e (db_ems db p) -> em_status e = ETrue) ->
      (forall e h, In e (db_ems db p) -> In h (em_hyps e) -> justified db n (p :: path) h) ->
      justified db (S n) path p.

Lemma existsb_eqb_false : forall p path, ~ In p path -> existsb (Z.eqb p) path = false.
Proof.
  intros p path H; apply not_true_iff_false; intro E.
  apply existsb_exists in E; destruct E as (x & Ix & Ex); apply Z.eqb_eq in Ex; subst; auto.
Qed.

Lemma filter_all : forall (f : emission -> bool) l, (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  intros f l H; induction l as [|x l IH]; simpl; auto.
  rewrite H by (left; auto); f_equal; apply IH; intros y Iy; apply H; right; auto.
Qed.

Lemma filter_none : forall (f : emission -> bool) l, (forall x, In x l -> f x = false) -> filter f l = [].
Proof.
  intros f l H; induction l as [|x l IH]; simpl; auto.
  rewrite H by (left; auto); apply IH; intros y Iy; apply H; right; auto.
Qed.

Lemma local_status_all_true : forall es, es <> [] -> (forall e, In e es -> em_status e = ETrue) ->
  local_status es = LBest ETrue es.
Proof.
  intros [|x es] Ne H; [congruence|]; unfold local_status; cbv beta iota zeta.
  assert (T : filter is_true_em (x :: es) = x :: es).
  { apply filter_all; intros e I; unfold is_true_em; rewrite H; auto. }
  assert (F : filter is_false_em (x :: es) = []).
  { apply filter_none; intros e I; unfold is_false_em; rewrite H; auto. }
  rewrite T, F; reflexivity.
Qed.

Lemma hyps_of_all_valid : forall res, res <> [] -> (forall eh, In eh res -> snd eh = HValid) ->
  exists l, hyps_of res = HSValid l.
Proof.
  unfold hyps_of; intros res Ne H.
  assert (G : forall r l0, (forall eh, In eh r -> snd eh = HValid) ->
    exists l, fold_left (fun acc eh => choose acc (em_emitter (fst eh)) (snd eh)) r (HSValid l0) = HSValid l).
  { induction r as [|eh r IH]; simpl; intros l0 Hr; [eauto|].
    rewrite (Hr eh) by (left; reflexivity); simpl; apply IH; intros x Ix; apply Hr; right; exact Ix. }
  destruct res as [|eh r]; [congruence|]; simpl.
  rewrite (H eh) by (left; reflexivity); simpl; apply G; intros x Ix; apply H; right; exact Ix.
Qed.

Lemma fold_hconj_v_all_valid : forall l a, a = HValid -> (forall x, In x l -> x = HValid) ->
  fold_left hconj_v l a = HValid.
Proof.
  induction l as [|y l IH]; simpl; intros a Ha Hl; auto.
  apply IH; auto; subst; rewrite (Hl y); auto.
Qed.

Theorem justified_consolidated_valid : forall db n path p, justified db n path p ->
  forall fuel, (n <= fuel)%nat -> valid_like (cons_v db fuel path p) = true.
Proof.
  intros db n; induction n as [|n IH]; intros path p J;
    inversion J as [n' path' p' NI K | n' path' p' NI K NE HT HJ]; subst.
  - intros [|f] Hf; [lia|]; simpl; rewrite existsb_eqb_false by auto; rewrite K; reflexivity.
  - intros [|f] Hf; [lia|]; simpl; rewrite existsb_eqb_false by auto.
    rewrite local_status_all_true by auto.
    set (res := map _ _).
    assert (HV : forall eh, In eh res -> snd eh = HValid).
    { intros eh I; apply in_res_map in I; destruct I as [I ->].
      apply fold_hconj_v_all_valid; auto; intros x Ix.
      apply in_map_iff in Ix; destruct Ix as (h & <- & Ih).
      pose proof (IH _ _ (HJ (fst eh) h I Ih) f ltac:(lia)) as V.
      destruct (cons_v db f (p :: path) h); simpl in *; congruence. }
    assert (NR : res <> []).
    { unfold res; simpl; destruct (db_ems db p); [congruence|discriminate]. }
    destruct (hyps_of_all_valid res NR HV) as [l E].
    destruct (db_kind db p) eqn:Kp; try congruence;
      unfold merge; fold res; rewrite E; reflexivity.
Qed.

(* ========================================================================= *)
(* A reachable violation is never consolidated dead                          *)
(* ========================================================================= *)

Lemma local_status_far : forall es e, In e es -> is_far_em e = true ->
  match local_status es with
  | LBest EFalseAndReach l => In e l
  | LInconsistent _ fs => In e fs
  | _ => False
  end.
Proof.
  intros [|x es] e I Fe; [contradiction|]; unfold local_status; cbv beta iota zeta.
  assert (Ff : is_false_em e = true) by (unfold is_far_em, is_false_em in *; destruct (em_status e); congruence).
  assert (IF : In e (filter is_false_em (x :: es))) by (apply filter_In; auto).
  destruct (filter is_true_em (x :: es)) as [|t ts];
  destruct (filter is_false_em (x :: es)) as [|g gs] eqn:F; try contradiction; cbv beta iota.
  - assert (IA : In e (filter is_far_em (g :: gs))) by (apply filter_In; auto).
    destruct (filter is_far_em (g :: gs)); [contradiction|exact IA].
  - exact IF.
Qed.

Lemma hyps_of_some_valid : forall res, (exists eh, In eh res /\ snd eh = HValid) ->
  (exists l, hyps_of res = HSValid l) \/ hyps_of res = HSInconsistent.
Proof.
  unfold hyps_of.
  assert (G : forall res acc,
    ((exists eh, In eh res /\ snd eh = HValid) \/ (exists l, acc = HSValid l) \/ acc = HSInconsistent) ->
    (exists l, fold_left (fun acc eh => choose acc (em_emitter (fst eh)) (snd eh)) res acc = HSValid l) \/
    fold_left (fun acc eh => choose acc (em_emitter (fst eh)) (snd eh)) res acc = HSInconsistent).
  { induction res as [|eh res IH]; simpl; intros acc H.
    - destruct H as [(x & [] & _)|[H|H] ]; auto.
    - apply IH. destruct H as [(x & [<-|Ix] & Vx)|[(l & ->)| -> ] ].
      + right; rewrite Vx; destruct acc; simpl; eauto.
      + left; exists x; auto.
      + right; destruct (snd eh); simpl; eauto.
      + right; right; reflexivity. }
  intros res H; apply G; left; exact H.
Qed.

Lemma merge_far : forall res l,
  (exists eh, In eh res /\ snd eh = HValid) ->
  existsb (fun eh => is_false_em (fst eh) && hvalidb (snd eh)) res = true ->
  match l with LBest EFalseAndReach _ | LInconsistent _ _ => True | _ => False end ->
  merge true res l = CInvalid \/ merge true res l = CInconsistent.
Proof.
  intros res l EV IM Hl; unfold merge.
  destruct (hyps_of_some_valid res EV) as [[l0 HS]|HS]; rewrite HS;
    destruct l as [|[] ?|? ?]; try contradiction;
    try (left; reflexivity); try (right; reflexivity).
  cbv zeta; rewrite IM;
    destruct (existsb (fun eh => is_true_em (fst eh) && hvalidb (snd eh)) res); simpl; [right|left]; reflexivity.
Qed.

Theorem false_reachable_reported : forall db f path p e,
  ~ In p path -> db_kind db p <> KAdmitted -> In e (db_ems db p) ->
  em_status e = EFalseAndReach -> em_hyps e = [] ->
  cons_v db (S f) path p = CInvalid \/ cons_v db (S f) path p = CInconsistent.
Proof.
  intros db f path p e NI K I S Hy; simpl; rewrite existsb_eqb_false by auto.
  assert (Fe : is_far_em e = true) by (unfold is_far_em; rewrite S; auto).
  pose proof (local_status_far _ _ I Fe) as LF; revert LF.
  destruct (local_status (db_ems db p)) as [|[] l|ts fs]; intro LF; try contradiction;
  destruct (db_kind db p); try congruence; apply merge_far; auto.
  all: first
    [ exists (e, HValid); split; auto; apply in_map_iff; exists e; split;
        [rewrite Hy; reflexivity | simpl; auto using in_or_app]
    | apply existsb_exists; exists (e, HValid); split;
        [ apply in_map_iff; exists e; split; [rewrite Hy; reflexivity | simpl; auto using in_or_app]
        | unfold is_false_em; simpl; rewrite S; reflexivity ] ].
Qed.


(* ========================================================================= *)
(* Report and call-site proxy                                                *)
(* ========================================================================= *)

Definition invalid_like (s : cstatus) : bool :=
  match s with CInvalid | CInvalidUnderHyp | CInconsistent => true | _ => false end.

(** The verified classification never reports a status that admits a
    reachable violation less severely than an unknown one. *)
Theorem classify_sound : forall s pend, invalid_like s = true -> rsev (classify_v s pend) >= 3.
Proof. intros [] pend H; simpl in H; try discriminate; simpl; lia. Qed.

(** The text report prints "Valid" exactly for [Valid]. *)
Theorem dump_valid_exact : forall s, dump s = TValid <-> s = CValid.
Proof. intros []; simpl; split; congruence. Qed.

(** Verified [merge true] never fabricates a dead status ([TDead]) unless
    some emitter actually has an invalid hypothesis ([HInvalid]). *)
Theorem merge_dead_requires_invalid_hyp : forall res l,
  dump (merge true res l) = TDead -> exists eh, In eh res /\ snd eh = HInvalid.
Proof.
  intros res l H; unfold merge in H.
  destruct (hyps_of res) eqn:HS.
  - destruct l as [|[] ?|? ?]; simpl in H; try discriminate.
    repeat match type of H with context [if ?c then _ else _] => destruct c end; discriminate.
  - destruct l as [|[] ?|? ?]; simpl in H; discriminate.
  - exact (hyps_of_invalid res HS).
  - destruct l; simpl in H; discriminate.
Qed.

(** Regression for the symmetrical #215 conflict case ([vm = true, im = false]):
    when a [True] emitter has valid hypotheses and a [False*] emitter only has
    [HUnknown] hypotheses (not [HInvalid]), upstream [merge false] fabricates
    [CValidButDead] ([TDead]), whereas verified [merge true] returns [CValid]
    ([TValid]). *)
Theorem conflict_valid_not_dead : forall e1 e2,
  is_true_em e1 = true -> is_false_em e2 = true ->
  let res := [(e1, HValid); (e2, HUnknown)] in
  let l := LInconsistent [e1] [e2] in
  merge false res l = CValidButDead /\ dump (merge false res l) = TDead /\
  merge true res l = CValid /\ dump (merge true res l) = TValid.
Proof.
  intros e1 e2 T1 F2; simpl.
  unfold merge, hyps_of; simpl.
  assert (F1 : is_false_em e1 = false) by (unfold is_true_em, is_false_em in *; destruct (em_status e1); congruence).
  assert (T2 : is_true_em e2 = false) by (unfold is_true_em, is_false_em in *; destruct (em_status e2); congruence).
  rewrite T1, F1, T2, F2; repeat split.
Qed.

Lemma fold_hconj_up_valid : forall l a, fold_left hconj_up l a = HValid ->
  (a = HValid \/ a = HDead) /\ forall x, In x l -> x = HValid \/ x = HDead.
Proof.
  induction l as [|x l IH]; simpl; intros a H.
  - split; [destruct a; simpl in H; auto; discriminate|intros _ []].
  - destruct (IH _ H) as [H1 H2].
    destruct a, x; simpl in H1; destruct H1 as [H1|H1]; try discriminate;
      (split; [auto|intros y [<-|Hy]; auto]).
Qed.

(** A callee precondition consolidated valid by the verified proxy has at
    least one call site and holds (or is dead) at every call site, direct or
    through a pointer. *)
Theorem callsite_proxy_sound : forall sites, proxy_v sites = CValid ->
  sites <> [] /\ forall c, In c sites -> reduce (cs_status c) = HValid \/ reduce (cs_status c) = HDead.
Proof.
  intros [|s sites] H; unfold proxy_v, proxy in H; [discriminate|].
  split; [discriminate|intros c I].
  destruct (fold_left hconj_up (map (fun c => reduce (cs_status c)) (s :: sites)) HValid) eqn:E;
    try discriminate.
  apply fold_hconj_up_valid in E; destruct E as [_ E]; apply E, in_map_iff; eauto.
Qed.

(** When no call sites are known (e.g. an address-taken function with no
    direct calls), upstream marks the precondition [CValid] vacuously whereas
    the verified proxy conservatively returns [CUnknown]. *)
Theorem proxy_empty_conservative : proxy_up [] = CValid /\ proxy_v [] = CUnknown.
Proof. split; reflexivity. Qed.

(** The verified proxy agrees with the upstream one when at least one call
    site is present and every call site is direct. *)
Theorem proxy_direct_agree : forall sites, sites <> [] -> forallb cs_direct sites = true ->
  proxy_v sites = proxy_up sites.
Proof.
  intros [|s sites] Ne H; [congruence|]; unfold proxy_v, proxy_up, proxy.
  assert (E : filter cs_direct (s :: sites) = s :: sites).
  { clear Ne; induction (s :: sites) as [|c r IH]; simpl in *; auto.
    apply andb_true_iff in H; destruct H as [H1 H2]; rewrite H1, IH; auto. }
  rewrite E; reflexivity.
Qed.

(* ========================================================================= *)
(* Soundness, non-vacuity and false-reachable reporting for consolidate_iter *)
(* ========================================================================= *)

Lemma dedup_db_aux_not_seen : forall db seen pe,
  In pe (dedup_db_aux seen db) -> PTree.get (pos_of_Z (pe_id pe)) seen = None.
Proof.
  induction db as [|x rest IH]; simpl; intros seen pe Hin; [contradiction|].
  destruct (PTree.get (pos_of_Z (pe_id x)) seen) eqn:Hs.
  - eapply IH; eauto.
  - destruct Hin as [<- | Hin]; [exact Hs|].
    apply IH in Hin.
    destruct (Z.eq_dec (pe_id pe) (pe_id x)) as [Heq|Hne].
    + rewrite Heq, PTree.gss in Hin; discriminate.
    + rewrite PTree.gso in Hin; [exact Hin | intro Hc; apply Hne, pos_of_Z_inj; exact Hc].
Qed.

Lemma dedup_db_aux_nodup : forall db seen,
  NoDup (map pe_id (dedup_db_aux seen db)).
Proof.
  induction db as [|x rest IH]; simpl; intros seen; [constructor|].
  destruct (PTree.get (pos_of_Z (pe_id x)) seen) eqn:Hs; [apply IH|].
  simpl; constructor; [|apply IH].
  intro Hin; apply in_map_iff in Hin; destruct Hin as (y & Hy & Iy).
  apply dedup_db_aux_not_seen in Iy.
  rewrite Hy, PTree.gss in Iy; discriminate.
Qed.

Lemma dedup_db_nodup : forall db, NoDup (map pe_id (dedup_db db)).
Proof. intro db; apply dedup_db_aux_nodup. Qed.

Lemma dedup_db_aux_iff : forall db seen p pe,
  PTree.get (pos_of_Z p) seen = None ->
  (db_find db p = Some pe <-> In pe (dedup_db_aux seen db) /\ pe_id pe = p).
Proof.
  induction db as [|x rest IH]; simpl; intros seen p pe Hseen.
  - split; [discriminate | intros [[] _]].
  - destruct (PTree.get (pos_of_Z (pe_id x)) seen) eqn:Hx.
    + assert (Hne : Z.eqb (pe_id x) p = false).
      { apply Z.eqb_neq; intro Heq; subst; congruence. }
      rewrite Hne; apply IH; exact Hseen.
    + destruct (Z.eqb (pe_id x) p) eqn:Heq.
      * apply Z.eqb_eq in Heq; subst.
        split.
        -- intro H; inversion H; subst; split; [left; reflexivity | reflexivity].
        -- intros [[<- | Hin] Hid]; [reflexivity|].
           apply dedup_db_aux_not_seen in Hin.
           rewrite Hid, PTree.gss in Hin; discriminate.
      * apply Z.eqb_neq in Heq.
        assert (Hseen' : PTree.get (pos_of_Z p) (PTree.set (pos_of_Z (pe_id x)) tt seen) = None).
        { rewrite PTree.gso; [exact Hseen | intro Hc; apply Heq; symmetry; apply pos_of_Z_inj; exact Hc]. }
        rewrite (IH _ p pe Hseen').
        split.
        -- intros [Hin Hid]; split; [right; exact Hin | exact Hid].
        -- intros [[<- | Hin] Hid]; [congruence | split; assumption].
Qed.

Lemma dedup_db_iff : forall db p pe,
  db_find db p = Some pe <-> In pe (dedup_db db) /\ pe_id pe = p.
Proof.
  intros db p pe; apply dedup_db_aux_iff; apply PTree.gempty.
Qed.

Lemma step_all_fst_notin : forall entries prev next ch q,
  ~ In q (map pe_id entries) ->
  PTree.get (pos_of_Z q) (fst (step_all entries prev next ch)) =
  PTree.get (pos_of_Z q) next.
Proof.
  induction entries as [|pe rest IH]; simpl; intros prev next ch q Hni; [reflexivity|].
  assert (Hne : pe_id pe <> q) by (intro H; apply Hni; left; exact H).
  assert (Hni' : ~ In q (map pe_id rest)) by (intro H; apply Hni; right; exact H).
  rewrite IH by exact Hni'.
  rewrite PTree.gso; [reflexivity | intro Hc; apply Hne; symmetry; apply pos_of_Z_inj; exact Hc].
Qed.

Lemma step_all_fst_in : forall entries prev next ch pe,
  NoDup (map pe_id entries) ->
  In pe entries ->
  PTree.get (pos_of_Z (pe_id pe)) (fst (step_all entries prev next ch)) =
  Some (step_entry prev pe).
Proof.
  induction entries as [|x rest IH]; simpl; intros prev next ch pe ND Hin; [contradiction|].
  inversion ND as [|? ? Hni ND']; subst.
  destruct Hin as [<- | Hin].
  - rewrite step_all_fst_notin by exact Hni.
    apply PTree.gss.
  - apply IH; assumption.
Qed.

Lemma step_all_snd_false : forall entries prev next ch,
  snd (step_all entries prev next ch) = false ->
  ch = false /\
  forall pe, In pe entries -> env_get prev (pe_id pe) = step_entry prev pe.
Proof.
  induction entries as [|pe rest IH]; simpl; intros prev next ch H.
  - split; [exact H | intros _ []].
  - apply IH in H; destruct H as [Hch Hrest].
    apply orb_false_iff in Hch; destruct Hch as [Hch Hneg].
    apply negb_false_iff in Hneg; apply cstatus_eqb_eq in Hneg.
    split; [exact Hch | intros x [<- | Ix]; [exact Hneg | apply Hrest; exact Ix]].
Qed.

Definition step_env (entries : pdb) (env : PTree.t cstatus) : PTree.t cstatus :=
  fst (step_all entries env (PTree.empty cstatus) false).

Fixpoint iter_raw (fuel : nat) (entries : pdb) (env : PTree.t cstatus) : PTree.t cstatus :=
  match fuel with
  | O => env
  | S f => iter_raw f entries (step_env entries env)
  end.

Lemma iter_raw_S_r : forall k entries env,
  iter_raw (S k) entries env = step_env entries (iter_raw k entries env).
Proof.
  induction k as [|k IH]; intros entries env; simpl; [reflexivity | apply IH].
Qed.

Lemma step_env_get_in : forall entries env pe,
  NoDup (map pe_id entries) ->
  In pe entries ->
  env_get (step_env entries env) (pe_id pe) = step_entry env pe.
Proof.
  intros entries env pe ND Hin; unfold env_get, step_env.
  rewrite (step_all_fst_in entries env (PTree.empty cstatus) false pe ND Hin); reflexivity.
Qed.

Lemma step_env_get_notin : forall entries env q,
  ~ In q (map pe_id entries) ->
  env_get (step_env entries env) q = CUnknown.
Proof.
  intros entries env q Hni; unfold env_get, step_env.
  rewrite step_all_fst_notin by exact Hni; rewrite PTree.gempty; reflexivity.
Qed.

Lemma step_entry_ext : forall e1 e2 pe,
  (forall q, env_get e1 q = env_get e2 q) ->
  step_entry e1 pe = step_entry e2 pe.
Proof.
  intros e1 e2 pe Hext; unfold step_entry.
  destruct (pe_kind pe), (local_status (pe_ems pe)); try reflexivity;
  f_equal; apply map_ext; intro e; f_equal; f_equal; apply map_ext; intro h;
  rewrite Hext; reflexivity.
Qed.

Lemma step_env_ext : forall entries e1 e2,
  NoDup (map pe_id entries) ->
  (forall q, env_get e1 q = env_get e2 q) ->
  forall q, env_get (step_env entries e1) q = env_get (step_env entries e2) q.
Proof.
  intros entries e1 e2 ND Hext q.
  destruct (in_dec Z.eq_dec q (map pe_id entries)) as [Hin|Hni].
  - apply in_map_iff in Hin; destruct Hin as (pe & <- & Ipe).
    rewrite !step_env_get_in by assumption.
    apply step_entry_ext; exact Hext.
  - rewrite !step_env_get_notin by exact Hni; reflexivity.
Qed.

Lemma iter_raw_ext : forall k entries e1 e2,
  NoDup (map pe_id entries) ->
  (forall q, env_get e1 q = env_get e2 q) ->
  forall q, env_get (iter_raw k entries e1) q = env_get (iter_raw k entries e2) q.
Proof.
  induction k as [|k IH]; intros entries e1 e2 ND Hext q; simpl; [apply Hext|].
  apply IH; [exact ND | apply step_env_ext; assumption].
Qed.

Lemma iter_raw_fixpoint : forall k entries env,
  NoDup (map pe_id entries) ->
  (forall q, env_get (step_env entries env) q = env_get env q) ->
  forall q, env_get (iter_raw k entries env) q = env_get env q.
Proof.
  induction k as [|k IH]; intros entries env ND Hfp q; simpl; [reflexivity|].
  rewrite (iter_raw_ext k entries (step_env entries env) env ND Hfp q).
  apply IH; assumption.
Qed.

Lemma iter_fix_eq_iter_raw : forall fuel entries env,
  NoDup (map pe_id entries) ->
  (forall q, ~ In q (map pe_id entries) -> env_get env q = CUnknown) ->
  forall q, env_get (iter_fix fuel entries env) q = env_get (iter_raw fuel entries env) q.
Proof.
  induction fuel as [|f IH]; intros entries env ND Hdom q; simpl; [reflexivity|].
  destruct (step_all entries env (PTree.empty cstatus) false) as [next ch] eqn:Hstep.
  assert (Hnext : next = step_env entries env).
  { unfold step_env; rewrite Hstep; reflexivity. }
  subst next.
  destruct ch.
  - apply IH; [exact ND|].
    intros x Hni; apply step_env_get_notin; exact Hni.
  - assert (Hsnd : snd (step_all entries env (PTree.empty cstatus) false) = false).
    { rewrite Hstep; reflexivity. }
    destruct (step_all_snd_false _ _ _ _ Hsnd) as [_ Hunch].
    assert (Heq : forall x, env_get (step_env entries env) x = env_get env x).
    { intro x; destruct (in_dec Z.eq_dec x (map pe_id entries)) as [Hin|Hni].
      - apply in_map_iff in Hin; destruct Hin as (pe & <- & Ipe).
        rewrite step_env_get_in by assumption; symmetry; apply Hunch; exact Ipe.
      - rewrite step_env_get_notin by exact Hni; symmetry; apply Hdom; exact Hni. }
    assert (Hfp : forall x, env_get (step_env entries (step_env entries env)) x = env_get (step_env entries env) x).
    { intro x; rewrite (step_env_ext entries (step_env entries env) env ND Heq x); reflexivity. }
    symmetry; apply iter_raw_fixpoint; assumption.
Qed.

Section SOUNDNESS_ITER.

Variable db : pdb.
Variable tv : Z -> Prop.

Hypothesis emit_true_sound : forall p e, In e (db_ems db p) -> em_status e = ETrue ->
  (forall h, In h (em_hyps e) -> tv h) -> tv p.
Hypothesis emit_false_sound : forall p e, In e (db_ems db p) -> is_false_em e = true ->
  (forall h, In h (em_hyps e) -> tv h) -> ~ tv p.
Hypothesis admitted_hold : forall p, db_kind db p = KAdmitted -> tv p.
Hypothesis unverifiable_hold : forall p, db_kind db p = KUnverifiable -> db_ems db p = [] -> tv p.

Definition env_sound (env : PTree.t cstatus) : Prop :=
  forall p,
    (valid_like (env_get env p) = true -> tv p) /\
    (env_get env p = CInvalid -> ~ tv p).

Lemma step_entry_sound : forall env pe,
  env_sound env ->
  db_find db (pe_id pe) = Some pe ->
  (valid_like (step_entry env pe) = true -> tv (pe_id pe)) /\
  (step_entry env pe = CInvalid -> ~ tv (pe_id pe)).
Proof.
  intros env pe Henv Hfind; unfold step_entry; cbv zeta.
  assert (Hkind : db_kind db (pe_id pe) = pe_kind pe) by (unfold db_kind; rewrite Hfind; reflexivity).
  assert (Hems : db_ems db (pe_id pe) = pe_ems pe) by (unfold db_ems; rewrite Hfind; reflexivity).
  set (res := map (fun e => (e, hyp_fold_v (map (fun h => reduce (env_get env h)) (em_hyps e))))
                  (em_list (local_status (pe_ems pe)))).
  assert (HR : forall eh, In eh res -> In (fst eh) (em_list (local_status (pe_ems pe)))).
  { intros eh I; apply in_res_map in I; tauto. }
  assert (HH : forall eh, In eh res -> snd eh = HValid -> forall h, In h (em_hyps (fst eh)) -> tv h).
  { intros eh I V h Ih; apply in_res_map in I; destruct I as [_ E]; rewrite V in E.
    symmetry in E; apply fold_hconj_v_valid in E; destruct E as [_ E].
    assert (Rv : reduce (env_get env h) = HValid).
    { apply E, in_map_iff; eauto. }
    apply reduce_valid in Rv; exact (proj1 (Henv h) Rv). }
  assert (Hmerge :
    (valid_like (merge true res (local_status (pe_ems pe))) = true -> tv (pe_id pe)) /\
    (merge true res (local_status (pe_ems pe)) = CInvalid -> ~ tv (pe_id pe))).
  { split; intro V.
    - apply valid_like_merge in V.
      destruct (merge_valid _ _ HR V) as (eh & I & Hv & T).
      apply (emit_true_sound (pe_id pe) (fst eh));
        [ rewrite Hems; apply em_list_in, HR, I
        | unfold is_true_em in T; destruct (em_status (fst eh)); congruence
        | apply (HH eh I Hv) ].
    - destruct (merge_invalid _ _ HR V) as (eh & I & Hv & Fe).
      apply (emit_false_sound (pe_id pe) (fst eh));
        [ rewrite Hems; apply em_list_in, HR, I | exact Fe | apply (HH eh I Hv) ]. }
  destruct (pe_kind pe) eqn:K; destruct (local_status (pe_ems pe)) eqn:L.
  all: first
    [ exact Hmerge
    | split; [intros _; apply admitted_hold; exact Hkind | intro V; discriminate V]
    | split; [intros _; apply unverifiable_hold; [exact Hkind | rewrite Hems; apply local_status_nil; exact L]
             | intro V; discriminate V]
    | split; intro V; discriminate V ].
Qed.

Lemma iter_raw_sound : forall k, env_sound (iter_raw k (dedup_db db) (PTree.empty cstatus)).
Proof.
  induction k as [|k IH]; intro p.
  - simpl; unfold env_get; rewrite PTree.gempty; split; discriminate.
  - rewrite iter_raw_S_r.
    destruct (in_dec Z.eq_dec p (map pe_id (dedup_db db))) as [Hin|Hni].
    + apply in_map_iff in Hin; destruct Hin as (pe & <- & Ipe).
      rewrite step_env_get_in by (auto using dedup_db_nodup).
      apply step_entry_sound; [exact IH|].
      apply dedup_db_iff; auto.
    + rewrite step_env_get_notin by exact Hni; split; discriminate.
Qed.

Theorem consolidation_iter_sound : forall p,
  (valid_like (consolidate_iter db p) = true -> tv p) /\
  (consolidate_iter db p = CInvalid -> ~ tv p).
Proof.
  intro p; unfold consolidate_iter.
  destruct (db_find db p) as [pe|] eqn:Hfind; [|split; discriminate].
  rewrite iter_fix_eq_iter_raw;
    [ apply iter_raw_sound
    | apply dedup_db_nodup
    | intros q _; unfold env_get; rewrite PTree.gempty; reflexivity ].
Qed.

End SOUNDNESS_ITER.

Lemma justified_weaken_path : forall db n path p,
  justified db n path p ->
  forall path', (forall x, In x path' -> In x path) ->
  justified db n path' p.
Proof.
  intros db n path p J; induction J as [n path p NI K | n path p NI K NE HT HJ IH];
    intros path' Hsub.
  - apply J_admit; [intro Hin; apply NI, Hsub; exact Hin | exact K].
  - apply J_true; try assumption.
    + intro Hin; apply NI, Hsub; exact Hin.
    + intros e h Ie Ih; apply (IH e h Ie Ih).
      intros x [<- | Ix]; [left; reflexivity | right; apply Hsub; exact Ix].
Qed.

Lemma justified_in_dedup : forall db n path p,
  justified db n path p ->
  exists pe, db_find db p = Some pe /\ In pe (dedup_db db) /\ pe_id pe = p.
Proof.
  intros db n path p J; inversion J as [n' path' p' NI K | n' path' p' NI K NE HT HJ]; subst.
  - unfold db_kind in K; destruct (db_find db p) as [pe|] eqn:E; [|discriminate].
    pose proof (proj1 (dedup_db_iff db p pe) E) as [Hin Hid].
    exists pe; auto.
  - unfold db_ems in NE; destruct (db_find db p) as [pe|] eqn:E; [|congruence].
    pose proof (proj1 (dedup_db_iff db p pe) E) as [Hin Hid].
    exists pe; auto.
Qed.

Lemma justified_rebound : forall db n path p,
  justified db n path p ->
  NoDup path ->
  (forall x, In x path -> In x (map pe_id (dedup_db db))) ->
  justified db (length (dedup_db db) - length path) path p.
Proof.
  intros db n path p J; induction J as [n path p NI K | n path p NI K NE HT HJ IH];
    intros ND Hin.
  - assert (Hp : In p (map pe_id (dedup_db db))).
    { destruct (justified_in_dedup _ _ _ _ (J_admit db n path p NI K)) as (pe & _ & Ipe & Hid).
      apply in_map_iff; exists pe; auto. }
    assert (Hlen : (S (length path) <= length (dedup_db db))%nat).
    { rewrite <- (length_map pe_id (dedup_db db)).
      change (S (length path)) with (length (p :: path)).
      apply NoDup_incl_length; [constructor; assumption|].
      intros x [<- | Ix]; [exact Hp | apply Hin; exact Ix]. }
    replace (length (dedup_db db) - length path)%nat
      with (S (length (dedup_db db) - S (length path)))%nat by lia.
    apply J_admit; assumption.
  - assert (Hp : In p (map pe_id (dedup_db db))).
    { destruct (justified_in_dedup _ _ _ _ (J_true db n path p NI K NE HT HJ)) as (pe & _ & Ipe & Hid).
      apply in_map_iff; exists pe; auto. }
    assert (Hlen : (S (length path) <= length (dedup_db db))%nat).
    { rewrite <- (length_map pe_id (dedup_db db)).
      change (S (length path)) with (length (p :: path)).
      apply NoDup_incl_length; [constructor; assumption|].
      intros x [<- | Ix]; [exact Hp | apply Hin; exact Ix]. }
    replace (length (dedup_db db) - length path)%nat
      with (S (length (dedup_db db) - length (p :: path)))%nat by (simpl; lia).
    apply J_true; try assumption.
    intros e h Ie Ih.
    apply (IH e h Ie Ih).
    + constructor; assumption.
    + intros x [<- | Ix]; [exact Hp | apply Hin; exact Ix].
Qed.

Lemma justified_iter_raw_valid : forall db n path p,
  justified db n path p ->
  forall k, (n <= k)%nat ->
  valid_like (env_get (iter_raw k (dedup_db db) (PTree.empty cstatus)) p) = true.
Proof.
  intros db n; induction n as [|n IH]; intros path p J;
    inversion J as [n' path' p' NI K | n' path' p' NI K NE HT HJ]; subst.
  - intros [|f] Hf; [lia|].
    destruct (justified_in_dedup _ _ _ _ J) as (pe & Hfind & Ipe & Hid).
    rewrite iter_raw_S_r, <- Hid, step_env_get_in by (auto using dedup_db_nodup).
    unfold step_entry; unfold db_kind in K; rewrite Hfind in K; rewrite K; reflexivity.
  - intros [|f] Hf; [lia|].
    destruct (justified_in_dedup _ _ _ _ J) as (pe & Hfind & Ipe & Hid).
    rewrite iter_raw_S_r, <- Hid, step_env_get_in by (auto using dedup_db_nodup).
    assert (Hkind : pe_kind pe = db_kind db p) by (unfold db_kind; rewrite Hfind; reflexivity).
    assert (Hems : pe_ems pe = db_ems db p) by (unfold db_ems; rewrite Hfind; reflexivity).
    unfold step_entry; cbv zeta; rewrite Hems, local_status_all_true by auto.
    set (res := map _ _).
    assert (HV : forall eh, In eh res -> snd eh = HValid).
    { intros eh I; apply in_res_map in I; destruct I as [I ->].
      apply fold_hconj_v_all_valid; auto; intros x Ix.
      apply in_map_iff in Ix; destruct Ix as (h & <- & Ih).
      pose proof (IH _ _ (HJ (fst eh) h I Ih) f ltac:(lia)) as V.
      destruct (env_get (iter_raw f (dedup_db db) (PTree.empty cstatus)) h); simpl in *; congruence. }
    assert (NR : res <> []).
    { unfold res; simpl; destruct (db_ems db p); [congruence|discriminate]. }
    destruct (hyps_of_all_valid res NR HV) as [l E].
    destruct (pe_kind pe) eqn:Kp; try congruence;
      unfold merge; fold res; rewrite E; reflexivity.
Qed.

Theorem justified_iter_valid : forall db n path p,
  justified db n path p ->
  valid_like (consolidate_iter db p) = true.
Proof.
  intros db n path p J.
  destruct (justified_in_dedup _ _ _ _ J) as (pe & Hfind & Ipe & Hid).
  unfold consolidate_iter; rewrite Hfind.
  rewrite iter_fix_eq_iter_raw;
    [| apply dedup_db_nodup
     | intros q _; unfold env_get; rewrite PTree.gempty; reflexivity ].
  assert (J0 : justified db n [] p).
  { eapply justified_weaken_path; [exact J | intros _ []]. }
  pose proof (justified_rebound db n [] p J0 (NoDup_nil _) (fun _ H => match H with end)) as Jb.
  simpl in Jb.
  apply (justified_iter_raw_valid db (length (dedup_db db) - 0) [] p Jb).
  lia.
Qed.

Theorem false_reachable_iter_reported : forall db p e,
  db_kind db p <> KAdmitted -> In e (db_ems db p) ->
  em_status e = EFalseAndReach -> em_hyps e = [] ->
  consolidate_iter db p = CInvalid \/ consolidate_iter db p = CInconsistent.
Proof.
  intros db p e K I S Hy.
  assert (Hfind_ex : exists pe, db_find db p = Some pe).
  { unfold db_ems in I; destruct (db_find db p) as [pe|]; [exists pe; reflexivity | contradiction]. }
  destruct Hfind_ex as [pe Hfind].
  pose proof (proj1 (dedup_db_iff db p pe) Hfind) as [Ipe Hid].
  unfold consolidate_iter; rewrite Hfind.
  rewrite iter_fix_eq_iter_raw;
    [| apply dedup_db_nodup
     | intros q _; unfold env_get; rewrite PTree.gempty; reflexivity ].
  rewrite iter_raw_S_r, <- Hid, step_env_get_in by (auto using dedup_db_nodup).
  assert (Hkind : pe_kind pe = db_kind db p) by (unfold db_kind; rewrite Hfind; reflexivity).
  assert (Hems : pe_ems pe = db_ems db p) by (unfold db_ems; rewrite Hfind; reflexivity).
  unfold step_entry; cbv zeta; rewrite Hems.
  assert (Fe : is_far_em e = true) by (unfold is_far_em; rewrite S; auto).
  pose proof (local_status_far _ _ I Fe) as LF; revert LF.
  destruct (local_status (db_ems db p)) as [|[] l|ts fs]; intro LF; try contradiction;
  destruct (pe_kind pe) eqn:Kp; try congruence; apply merge_far; auto.
  all: first
    [ exists (e, HValid); split; auto; apply in_map_iff; exists e; split;
        [rewrite Hy; reflexivity | simpl; auto using in_or_app]
    | apply existsb_exists; exists (e, HValid); split;
        [ apply in_map_iff; exists e; split; [rewrite Hy; reflexivity | simpl; auto using in_or_app]
        | unfold is_false_em; simpl; rewrite S; reflexivity ] ].
Qed.
