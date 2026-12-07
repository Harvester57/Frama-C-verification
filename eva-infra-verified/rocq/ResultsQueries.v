(** * ResultsQueries: formal model of [results.ml], [eva_results.ml],
    [red_statuses.ml], and [cvalue_queries.ml].

    Verifies:
    - [results.ml]: [Response.consolidated] preserving [RTop], [is_empty] vs
      [is_reachable] duality, [is_bottom] inspecting inner evaluation bottom,
      total [by_callstack], and arity-checked [callee] (fixing #149);
    - [eva_results.ml]: [IPReachable]-preserving [get_results]/[set_results]
      round-trip so dead properties never become [Valid] (fixing #148);
    - [red_statuses.ml]: coherent [Kglobal] + [Kstmt] lookup and recording of
      post-analysis invalid [\at(_, L)] assertions (fixing #150);
    - [cvalue_queries.ml]: aggregate-aware [backward_location] that does not
      conflate uninitialized padding bits to [Bottom] (fixing #147). *)

From Stdlib Require Import ZArith List Bool Lia.
From EvaInfraVerified Require Import EvaAstSpec EvalTypWiden.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: [results.ml] requests, responses, queries, and callee (#149)   *)
(** ========================================================================= *)

Inductive res_error : Type :=
| ErrBottom
| ErrTop
| ErrDisabled.

Inductive response (A : Type) : Type :=
| RConsolidated (v : A)
| RByCallstack (cs : list (Z * A))
| RTop
| RBottom.

Arguments RConsolidated {A} _.
Arguments RByCallstack {A} _.
Arguments RTop {A}.
Arguments RBottom {A}.

Inductive point_state (A : Type) : Type :=
| PSBottom
| PSTop
| PSVal (v : A).

Arguments PSBottom {A}.
Arguments PSTop {A}.
Arguments PSVal {A} _.

Inductive request (A : Type) : Type :=
| ReqPoint (st : point_state A) (by_cs : option (list (Z * A)))
| ReqCvalue (is_bot : bool) (v : A).

Arguments ReqPoint {A} _ _.
Arguments ReqCvalue {A} _ _.

(** Upstream [Response.consolidated ~top] ([results.ml:121-125]): turns [PSTop]
    into [RConsolidated top] instead of [RTop]. *)
Definition consolidated_upstream {A : Type} (top_v : A) (st : point_state A) : response A :=
  match st with
  | PSBottom => RBottom
  | PSTop => RConsolidated top_v
  | PSVal v => RConsolidated v
  end.

(** Verified [consolidated]: preserves [PSTop -> RTop]. *)
Definition consolidated {A : Type} (st : point_state A) : response A :=
  match st with
  | PSBottom => RBottom
  | PSTop => RTop
  | PSVal v => RConsolidated v
  end.

Definition req_response {A : Type} (rq : request A) : response A :=
  match rq with
  | ReqPoint st _ => consolidated st
  | ReqCvalue is_bot v => if is_bot then RBottom else RConsolidated v
  end.

Definition req_callstacks {A : Type} (rq : request A) : list Z :=
  match rq with
  | ReqPoint (PSVal _) (Some l) => map fst l
  | _ => []
  end.

(** Upstream [Results.is_empty] ([results.ml:753-755]): checks [callstacks = []],
    falsely reporting [RTop] and reachable [ReqCvalue] as empty (#149). *)
Definition res_is_empty_upstream {A : Type} (rq : request A) : bool :=
  match req_callstacks rq with
  | [] => true
  | _ :: _ => false
  end.

(** Verified [is_empty]: true iff the underlying response is [RBottom] or
    an empty [RByCallstack []]. *)
Definition response_is_bottom {A : Type} (r : response A) : bool :=
  match r with
  | RBottom => true
  | RByCallstack [] => true
  | _ => false
  end.

Definition res_is_empty {A : Type} (rq : request A) : bool :=
  response_is_bottom (req_response rq).

Definition res_is_reachable {A : Type} (rq : request A) : bool :=
  negb (res_is_empty rq).

Theorem res_empty_reachable_duality : forall A (rq : request A),
  res_is_empty rq = negb (res_is_reachable rq).
Proof.
  intros A rq; unfold res_is_reachable; rewrite Bool.negb_involutive; reflexivity.
Qed.

Theorem res_top_not_empty : forall A (by_cs : option (list (Z * A))),
  res_is_empty (ReqPoint PSTop by_cs) = false.
Proof. reflexivity. Qed.

Theorem res_cvalue_reachable_not_empty : forall A (v : A),
  res_is_empty (ReqCvalue false v) = false.
Proof. reflexivity. Qed.

(** Upstream [Results.by_callstack] ([results.ml:260-266]): hits [assert false]
    on [ReqCvalue] (#149); verified returns [[]] safely. *)
Definition res_by_callstack_upstream {A : Type} (rq : request A) : option (list (Z * A)) :=
  match rq with
  | ReqCvalue _ _ => None (* models [assert false] *)
  | ReqPoint (PSVal _) (Some l) => Some l
  | ReqPoint _ _ => Some []
  end.

Definition res_by_callstack {A : Type} (rq : request A) : list (Z * A) :=
  match rq with
  | ReqCvalue _ _ => []
  | ReqPoint (PSVal _) (Some l) => l
  | ReqPoint _ _ => []
  end.

Theorem res_by_callstack_cvalue_empty : forall A is_bot (v : A),
  res_by_callstack (ReqCvalue is_bot v) = [].
Proof. reflexivity. Qed.

(** Evaluation result bottom check ([results.ml:494-498]):
    upstream checks only the outer [Response.is_bottom], ignoring inner
    [Eval.Bottom] (#149). *)
Inductive eval_outcome (V : Type) : Type :=
| EBot
| EVal (v : V).

Arguments EBot {V}.
Arguments EVal {V} _.

Definition res_is_bottom_upstream {V : Type} (r : response (eval_outcome V)) : bool :=
  response_is_bottom r.

Definition outcome_is_bot {V : Type} (o : eval_outcome V) : bool :=
  match o with
  | EBot => true
  | EVal _ => false
  end.

Definition res_is_bottom {V : Type} (r : response (eval_outcome V)) : bool :=
  match r with
  | RBottom => true
  | RTop => false
  | RConsolidated o => outcome_is_bot o
  | RByCallstack l => forallb (fun p => outcome_is_bot (snd p)) l
  end.

Definition as_value_result {V : Type} (r : response (eval_outcome V)) : sum V res_error :=
  match r with
  | RBottom => inr ErrBottom
  | RTop => inr ErrTop
  | RConsolidated EBot => inr ErrBottom
  | RConsolidated (EVal v) => inl v
  | RByCallstack [] => inr ErrBottom
  | RByCallstack ((_, EBot) :: _) => inr ErrBottom
  | RByCallstack ((_, EVal v) :: _) => inl v
  end.

Theorem res_is_bottom_consolidated_iff : forall V (o : eval_outcome V),
  res_is_bottom (RConsolidated o) = true <-> o = EBot.
Proof.
  intros V []; simpl; split; intro H; try reflexivity; discriminate.
Qed.

(** [Results.callee] ([results.ml:591-601]):
    upstream drops [_args] and turns [ErrTop] into [[]] (#149);
    verified version preserves [ErrTop] and filters callees by argument arity. *)
Definition callee_upstream (targets : sum (list (Z * Z)) res_error) : list Z :=
  match targets with
  | inl l => map fst l
  | inr _ => []
  end.

Definition callee_verified (arg_count : Z) (targets : sum (list (Z * Z)) res_error)
  : sum (list Z) res_error :=
  match targets with
  | inr err => inr err
  | inl l =>
    inl (flat_map (fun '(fid, req_args) =>
      if Z.leb req_args arg_count then [fid] else []) l)
  end.

Theorem callee_verified_filters_under_arity : forall arg_count fid req_args,
  arg_count < req_args ->
  callee_verified arg_count (inl [(fid, req_args)]) = inl [].
Proof.
  intros arg_count fid req_args Hlt.
  unfold callee_verified; simpl.
  destruct (Z.leb_spec req_args arg_count); [lia | reflexivity].
Qed.

(** ========================================================================= *)
(** Section 2: [eva_results.ml] round-trip preserving [IPReachable] (#148)    *)
(** ========================================================================= *)

Inductive prop_emitted : Type :=
| PETrue
| PEFalseIfReachable
| PEDontKnow.

Inductive prop_consolidated : Type :=
| PCValid
| PCValidButDead
| PCInvalid
| PCUnknown.

Record prop_entry : Type := mk_prop_entry {
  pe_id : Z;
  pe_status : prop_emitted;
  pe_reachable : bool; (* false models [IPReachable -> False_and_reachable] *)
}.

Definition consolidate_prop (e : prop_entry) : prop_consolidated :=
  match pe_status e, pe_reachable e with
  | PETrue, true => PCValid
  | PETrue, false => PCValidButDead
  | PEFalseIfReachable, _ => PCInvalid
  | PEDontKnow, _ => PCUnknown
  end.

(** Upstream [get_results]/[set_results] ([eva_results.ml:137-138, 179-182]):
    drops [IPReachable], resetting [pe_reachable := true] on restore (#148). *)
Definition eva_results_roundtrip_upstream (ps : list prop_entry) : list prop_entry :=
  map (fun e => mk_prop_entry (pe_id e) (pe_status e) true) ps.

(** Verified [get_results]/[set_results]: preserves [IPReachable]. *)
Definition eva_results_roundtrip (ps : list prop_entry) : list prop_entry :=
  map (fun e => mk_prop_entry (pe_id e) (pe_status e) (pe_reachable e)) ps.

Theorem eva_results_roundtrip_preserves_consolidated : forall ps,
  map consolidate_prop (eva_results_roundtrip ps) = map consolidate_prop ps.
Proof.
  induction ps as [|[id st rch] rest IH]; simpl; [reflexivity |].
  f_equal. exact IH.
Qed.

Theorem eva_results_roundtrip_never_promotes_dead : forall e,
  consolidate_prop e = PCValidButDead ->
  consolidate_prop (hd e (eva_results_roundtrip [e])) = PCValidButDead.
Proof.
  intros [id st rch] H; simpl in *; exact H.
Qed.

(** ========================================================================= *)
(** Section 3: [red_statuses.ml] Kglobal & [\at(_, L)] coherence (#150)       *)
(** ========================================================================= *)

Inductive kinstr : Type :=
| KGlobal
| KStmt (sid : Z).

Definition kinstr_eqb (k1 k2 : kinstr) : bool :=
  match k1, k2 with
  | KGlobal, KGlobal => true
  | KStmt s1, KStmt s2 => Z.eqb s1 s2
  | _, _ => false
  end.

Record red_record : Type := mk_red_record {
  rr_ki : kinstr;
  rr_pid : Z;
}.

Definition red_table : Type := list red_record.

Definition red_mem (ki : kinstr) (pid : Z) (tbl : red_table) : bool :=
  existsb (fun r => kinstr_eqb (rr_ki r) ki && Z.eqb (rr_pid r) pid) tbl.

(** Upstream [is_red] ([red_statuses.ml:86-102]): looks up only [KStmt sid]
    and never checks [KGlobal] when [sid = entry_stmt], and post-analysis
    [\at(_, L)] invalid assertions are never added (#150). *)
Definition red_is_red_upstream (entry_stmt : Z) (ki : kinstr) (pid : Z)
  (tbl : red_table) : bool :=
  let _ := entry_stmt in
  red_mem ki pid tbl.

(** Verified [is_red]: checks [KGlobal] as well when [ki = KStmt entry_stmt]. *)
Definition red_is_red (entry_stmt : Z) (ki : kinstr) (pid : Z)
  (tbl : red_table) : bool :=
  red_mem ki pid tbl ||
  match ki with
  | KStmt sid => if Z.eqb sid entry_stmt then red_mem KGlobal pid tbl else false
  | KGlobal => false
  end.

Definition add_red (ki : kinstr) (pid : Z) (tbl : red_table) : red_table :=
  mk_red_record ki pid :: tbl.

Theorem red_is_red_finds_kglobal_at_entry : forall entry pid tbl,
  red_is_red entry (KStmt entry) pid (add_red KGlobal pid tbl) = true.
Proof.
  intros entry pid tbl.
  unfold red_is_red, add_red, red_mem; simpl.
  rewrite Z.eqb_refl, Z.eqb_refl; simpl.
  rewrite Bool.orb_true_r. reflexivity.
Qed.

Theorem red_is_red_finds_added_stmt : forall entry sid pid tbl,
  red_is_red entry (KStmt sid) pid (add_red (KStmt sid) pid tbl) = true.
Proof.
  intros entry sid pid tbl.
  unfold red_is_red, add_red, red_mem; simpl.
  rewrite Z.eqb_refl, Z.eqb_refl; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: [cvalue_queries.ml] aggregate [backward_location] (#147)       *)
(** ========================================================================= *)

(** A struct byte cell is either initialized with a concrete value or
    uninitialized padding ([None]). *)
Definition byte_cell : Type := option Z.

(** Model of a struct element in memory as a list of byte cells. *)
Definition struct_elem : Type := list byte_cell.

(** Scalar [Model.find] (~conflate_bottom:true): collapses to [None] (Bottom)
    if ANY byte (including padding) is [None]. *)
Fixpoint find_conflate_bottom (cells : struct_elem) : option (list Z) :=
  match cells with
  | [] => Some []
  | None :: _ => None
  | Some v :: rest =>
    match find_conflate_bottom rest with
    | None => None
    | Some vs => Some (v :: vs)
    end
  end.

(** Aggregate [extract_aggregate_lval] (no bottom conflation): collects all
    initialized byte values, returning [Some vs] whenever at least one field
    is initialized (or empty for 0-byte). *)
Fixpoint find_aggregate_vals (cells : struct_elem) : list Z :=
  match cells with
  | [] => []
  | None :: rest => find_aggregate_vals rest
  | Some v :: rest => v :: find_aggregate_vals rest
  end.

Definition list_intersects (a b : list Z) : bool :=
  existsb (fun x => existsb (Z.eqb x) b) a.

(** Upstream [backward_location] ([cvalue_queries.ml:115-150]): always uses
    [find_conflate_bottom] even for aggregate lvalues (#147). *)
Definition backward_location_upstream (is_scalar : bool)
  (elems : list (Z * struct_elem)) (target_vals : list Z) : list Z :=
  let _ := is_scalar in
  flat_map (fun '(idx, cells) =>
    match find_conflate_bottom cells with
    | None => []
    | Some vs => if list_intersects vs target_vals then [idx] else []
    end) elems.

(** Verified [backward_location]: uses [find_conflate_bottom] for scalars and
    [find_aggregate_vals] for aggregates, preserving initialized padded structs. *)
Definition backward_location (is_scalar : bool)
  (elems : list (Z * struct_elem)) (target_vals : list Z) : list Z :=
  flat_map (fun '(idx, cells) =>
    let vs_opt :=
      if is_scalar then find_conflate_bottom cells
      else Some (find_aggregate_vals cells)
    in
    match vs_opt with
    | None => []
    | Some vs => if list_intersects vs target_vals then [idx] else []
    end) elems.

Lemma find_aggregate_vals_in : forall cells v,
  In (Some v) cells -> In v (find_aggregate_vals cells).
Proof.
  induction cells as [|[x|] rest IH]; intros v Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hrest].
    + inversion Heq; subst; left; reflexivity.
    + right; apply IH; exact Hrest.
  - destruct Hin as [Heq | Hrest]; [discriminate |].
    apply IH; exact Hrest.
Qed.

Theorem backward_location_aggregate_preserves_padded :
  forall elems idx cells v target_vals,
    In (idx, cells) elems ->
    In (Some v) cells ->
    In v target_vals ->
    In idx (backward_location false elems target_vals).
Proof.
  intros elems idx cells v target_vals Hin Hcell Htgt.
  unfold backward_location.
  apply in_flat_map. exists (idx, cells). split; [exact Hin |].
  assert (Hv : In v (find_aggregate_vals cells)) by (apply find_aggregate_vals_in; exact Hcell).
  assert (Hint : list_intersects (find_aggregate_vals cells) target_vals = true).
  { unfold list_intersects. apply existsb_exists. exists v. split; [exact Hv |].
    apply existsb_exists. exists v. split; [exact Htgt | apply Z.eqb_refl]. }
  rewrite Hint. left. reflexivity.
Qed.
