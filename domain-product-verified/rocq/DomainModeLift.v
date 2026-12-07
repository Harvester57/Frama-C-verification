(** * DomainModeLift: per-function domain modes ([Domain_mode]), the
    restriction functor [Domain_builder.Restrict], the abstraction
    configuration ([Abstractions.Config.configure]) and the conversions
    of [Domain_lift] / [Value_lift].

    Upstream (Frama-C 34.0~beta, plugins/eva/src):
    - [domains/domain_mode.ml]: permissions, modes, [Mode.of_string],
      [Mode.to_string], [Function_Mode.of_string] / [to_string];
    - [domains/domain_builder.ml:306-648]: [Restrict] (mode join / narrow,
      [make_query], [make_transfer], [assign] with the [logic_assign None]
      fallback, [start_call] with [start_analysis], [finalize_call],
      scoping through [lift], MemExec [relate]/[filter]/[reuse]);
    - [engine/abstractions.ml:779-798]: [Config.configure];
    - [domains/domain_lift.ml]: [Domain_lift.Make] over [Conversion]s.

    Main results: [restrict_assign_sound] (needs the domain's havoc to be
    sound: the taint domain's upstream [logic_assign None] is not, #104),
    [restrict_extract_sound] with [restrict_bound_absent_top] (every base is
    readable only for [AbsentTop] domains: [cvalue] is not, #105),
    [restrict_start_call_sound] (the state kept without write permission
    must hold no fact on the formals), [cfg_fixed_wraps_only_absent_top],
    [lift_dom_ok]. *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes.
From DomainProductVerified Require Import ProductTypes ValueProduct.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Permissions and modes (domain_mode.ml:9-55)                    *)
(** ========================================================================= *)

Record perm : Type := mk_perm { p_read : bool; p_write : bool }.
Record mode : Type := mk_mode { m_current : perm; m_calls : perm }.

Definition perm_all : perm := mk_perm true true.
Definition perm_no : perm := mk_perm false false.

Definition mode_default : mode := mk_mode perm_all perm_no.
Definition mode_all : mode := mk_mode perm_all perm_all.
Definition mode_none : mode := mk_mode perm_no perm_no.

Definition perm_merge (f : bool -> bool -> bool) (p1 p2 : perm) : perm :=
  mk_perm (f (p_read p1) (p_read p2)) (f (p_write p1) (p_write p2)).

Definition mode_merge (f : bool -> bool -> bool) (m1 m2 : mode) : mode :=
  mk_mode (perm_merge f (m_current m1) (m_current m2)) (perm_merge f (m_calls m1) (m_calls m2)).

(** [Restrict.Mode.join] and [Restrict.Mode.narrow]. *)
Definition mode_join : mode -> mode -> mode := mode_merge andb.
Definition mode_narrow : mode -> mode -> mode := mode_merge orb.

Definition perm_eqb (p q : perm) : bool :=
  Bool.eqb (p_read p) (p_read q) && Bool.eqb (p_write p) (p_write q).

Definition mode_eqb (m1 m2 : mode) : bool :=
  perm_eqb (m_current m1) (m_current m2) && perm_eqb (m_calls m1) (m_calls m2).

Lemma mode_eqb_eq : forall m1 m2, mode_eqb m1 m2 = true <-> m1 = m2.
Proof.
  intros [[r1 w1] [cr1 cw1]] [[r2 w2] [cr2 cw2]]. unfold mode_eqb, perm_eqb. simpl.
  rewrite !andb_true_iff. split.
  - intros [[E1 E2] [E3 E4]]. apply Bool.eqb_prop in E1, E2, E3, E4. subst. reflexivity.
  - intros E. inversion E; subst. rewrite !Bool.eqb_reflx. tauto.
Qed.

Theorem mode_join_comm : forall m1 m2, mode_join m1 m2 = mode_join m2 m1.
Proof.
  intros [[a b] [c d]] [[e f] [g h]]. unfold mode_join, mode_merge, perm_merge. simpl.
  rewrite (andb_comm a e), (andb_comm b f), (andb_comm c g), (andb_comm d h). reflexivity.
Qed.

Theorem mode_join_assoc : forall m1 m2 m3,
  mode_join m1 (mode_join m2 m3) = mode_join (mode_join m1 m2) m3.
Proof.
  intros [[a b] [c d]] [[e f] [g h]] [[i j] [k l]]. unfold mode_join, mode_merge, perm_merge.
  simpl. rewrite !andb_assoc. reflexivity.
Qed.

Theorem mode_join_idem : forall m, mode_join m m = m.
Proof. intros [[a b] [c d]]. unfold mode_join, mode_merge, perm_merge. simpl. rewrite !andb_diag. reflexivity. Qed.

Theorem mode_narrow_comm : forall m1 m2, mode_narrow m1 m2 = mode_narrow m2 m1.
Proof.
  intros [[a b] [c d]] [[e f] [g h]]. unfold mode_narrow, mode_merge, perm_merge. simpl.
  rewrite (orb_comm a e), (orb_comm b f), (orb_comm c g), (orb_comm d h). reflexivity.
Qed.

Theorem mode_narrow_idem : forall m, mode_narrow m m = m.
Proof. intros [[a b] [c d]]. unfold mode_narrow, mode_merge, perm_merge. simpl. rewrite !orb_diag. reflexivity. Qed.

(** A join never grants a write permission that one side lacks. *)
Theorem mode_join_write : forall m1 m2,
  p_write (m_current (mode_join m1 m2)) = true ->
  p_write (m_current m1) = true /\ p_write (m_current m2) = true.
Proof. intros m1 m2 H. simpl in H. apply andb_true_iff in H. exact H. Qed.

(** ========================================================================= *)
(** Section 2: Mode strings ([Mode.of_string], [Function_Mode.of_string])    *)
(** ========================================================================= *)

(** Characters of a mode string: [r], [R], [w], [W], anything else. *)
Inductive mchar : Type := Mr | MR | Mw | MW | Mother.

Definition mchar_eqb (a b : mchar) : bool :=
  match a, b with
  | Mr, Mr | MR, MR | Mw, Mw | MW, MW | Mother, Mother => true
  | _, _ => false
  end.

Definition mode_of_chars (cs : list mchar) : option mode :=
  if existsb (mchar_eqb Mother) cs then None
  else Some (mk_mode (mk_perm (existsb (mchar_eqb Mr) cs) (existsb (mchar_eqb Mw) cs))
                     (mk_perm (existsb (mchar_eqb MR) cs) (existsb (mchar_eqb MW) cs))).

Definition mode_to_chars (m : mode) : list mchar :=
  (if p_read (m_current m) then [Mr] else []) ++
  (if p_write (m_current m) then [Mw] else []) ++
  (if p_read (m_calls m) then [MR] else []) ++
  (if p_write (m_calls m) then [MW] else []).

Theorem mode_chars_roundtrip : forall m, mode_of_chars (mode_to_chars m) = Some m.
Proof.
  intros [[a b] [c d]]. unfold mode_of_chars, mode_to_chars. simpl.
  destruct a, b, c, d; reflexivity.
Qed.

(** Suffix of a [-eva-domains-function] item after the function name. *)
Inductive fsuffix : Type :=
| FSBare
| FSMinus
| FSPlus (cs : list mchar).

Definition fmode_parse (s : fsuffix) : option mode :=
  match s with
  | FSBare => Some mode_default
  | FSMinus => Some mode_none
  | FSPlus [] => Some mode_all
  | FSPlus cs => mode_of_chars cs
  end.

(** [Function_Mode.to_string] (domain_mode.ml:74-75): always [f+chars]. *)
Definition fmode_print_upstream (m : mode) : fsuffix := FSPlus (mode_to_chars m).

(** Verified printing: [mode_none] is printed [f-], [mode_all] [f+]. *)
Definition fmode_print_fixed (m : mode) : fsuffix :=
  match mode_to_chars m with
  | [] => FSMinus
  | cs => FSPlus cs
  end.

Theorem fmode_print_fixed_roundtrip : forall m, fmode_parse (fmode_print_fixed m) = Some m.
Proof.
  intros [[a b] [c d]]. unfold fmode_print_fixed, fmode_parse, mode_to_chars. simpl.
  destruct a, b, c, d; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: [Domain_builder.Restrict]                                      *)
(** ========================================================================= *)

Definition is_write (m : mode) : bool := p_write (m_current m).
Definition is_read (m : mode) : bool := p_read (m_current m).

Definition rd_g {S : Type} (g : S -> cst -> Prop) (x : option (S * mode)) (c : cst) : Prop :=
  match x with
  | None => True
  | Some (s, _) => g s c
  end.

Definition rd_join {S : Type} (join : S -> S -> S) (x y : option (S * mode)) : option (S * mode) :=
  match x, y with
  | Some (a, m1), Some (b, m2) => Some (join a b, mode_join m1 m2)
  | _, _ => None
  end.

Definition rd_narrow {S : Type} (narrow : S -> S -> option S) (x y : option (S * mode))
    : option (option (S * mode)) :=
  match x, y with
  | None, s => Some s
  | s, None => Some s
  | Some (a, m1), Some (b, m2) =>
    match narrow a b with
    | Some r => Some (Some (r, mode_narrow m1 m2))
    | None => None
    end
  end.

Definition rd_incl {S : Type} (incl : S -> S -> bool) (x y : option (S * mode)) : bool :=
  match x, y with
  | _, None => true
  | None, _ => false
  | Some (a, _), Some (b, _) => incl a b
  end.

Definition rd_bound {S : Type} (bound : S -> base_id -> bool) (x : option (S * mode))
    (b : base_id) : bool :=
  match x with
  | None => true
  | Some (s, m) => if is_read m then bound s b else true
  end.

Definition rd_extract {S A : Type} (top : A) (ex : S -> base_id -> option A * status)
    (x : option (S * mode)) (b : base_id) : option A * status :=
  match x with
  | None => (Some top, SUnknown)
  | Some (s, m) => if is_read m then ex s b else (Some top, SUnknown)
  end.

(** [Restrict.assign] (domain_builder.ml:469-478). *)
Definition rd_assign {S A : Type}
    (assign : base_id -> list base_id -> A -> S -> option S) (havoc : base_id -> S -> S)
    (b : base_id) (srcs : list base_id) (v : A) (x : option (S * mode))
    : option (option (S * mode)) :=
  match x with
  | None => Some None
  | Some (s, m) =>
    if is_write m then
      match assign b srcs v s with
      | Some s' => Some (Some (s', m))
      | None => None
      end
    else Some (Some (havoc b s, m))
  end.

Definition rd_map {S : Type} (f : S -> S) (x : option (S * mode)) : option (S * mode) :=
  match x with
  | None => None
  | Some (s, m) => Some (f s, m)
  end.

(** [Restrict.lift]: only applied when the mode writes. *)
Definition rd_lift {S : Type} (f : S -> S) (x : option (S * mode)) : option (S * mode) :=
  match x with
  | None => None
  | Some (s, m) => if is_write m then Some (f s, m) else Some (s, m)
  end.

Definition rd_transfer {S : Type} (f : S -> option S) (x : option (S * mode))
    : option (option (S * mode)) :=
  match x with
  | None => Some None
  | Some (s, m) =>
    if is_write m then
      match f s with
      | Some s' => Some (Some (s', m))
      | None => None
      end
    else Some (Some (s, m))
  end.

Fixpoint mode_lookup (fm : list (Z * mode)) (kf : Z) : option mode :=
  match fm with
  | [] => None
  | (k, m) :: rest => if Z.eqb k kf then Some m else mode_lookup rest kf
  end.

(** [Restrict.start_call] (domain_builder.ml:499-526) with
    [start = Domain.start_call] and [analysis = start_analysis]. *)
Definition rd_start_with {S : Type} (start : S -> option S) (analysis : S -> S)
    (prev : option mode) (nm : mode) (s : S) : option (option (S * mode)) :=
  if is_write nm then
    match prev with
    | Some pm =>
      if is_write pm then
        match start s with
        | Some s' => Some (Some (s', nm))
        | None => None
        end
      else Some (Some (analysis s, nm))
    | None => Some (Some (analysis s, nm))
    end
  else Some (Some (s, nm)).

Definition rd_start_call {S : Type} (fm : list (Z * mode)) (kf : Z)
    (start : S -> option S) (analysis : S -> S) (starting : S)
    (x : option (S * mode)) : option (option (S * mode)) :=
  match x, mode_lookup fm kf with
  | Some (s, pm), Some nm => rd_start_with start analysis (Some pm) nm s
  | Some (s, pm), None => rd_start_with start analysis (Some pm) (mk_mode (m_calls pm) (m_calls pm)) s
  | None, Some nm => rd_start_with start analysis None nm starting
  | None, None => Some None
  end.

(** [Restrict.finalize_call] (domain_builder.ml:528-537). *)
Definition rd_finalize {S : Type} (fin : S -> S -> option S) (pre post : option (S * mode))
    : option (option (S * mode)) :=
  match pre, post with
  | Some (p, pm), Some (q, qm) =>
    if is_write qm then
      match fin p q with
      | Some r => Some (Some (r, pm))
      | None => None
      end
    else Some (Some (q, pm))
  | _, _ => Some None
  end.

Definition rd_relate {S : Type} (rel : list base_id -> S -> option (list base_id))
    (bs : list base_id) (x : option (S * mode)) : option (list base_id) :=
  match x with
  | None => Some []
  | Some (s, _) => rel bs s
  end.

Definition rd_reuse {S : Type} (reuse : list base_id -> S -> S -> S) (bs : list base_id)
    (cur out : option (S * mode)) : option (S * mode) :=
  match cur, out with
  | Some (c, m), Some (o, _) => Some (reuse bs c o, m)
  | _, _ => None
  end.

(** ========================================================================= *)
(** Section 4: Soundness of [Restrict]                                        *)
(** ========================================================================= *)

Definition unconstrained {V : ValDom} (D : Dom V) (vs : list base_id) (s : ds D) : Prop :=
  forall c c', dg D s c -> agree_out vs c c' -> dg D s c'.

Theorem restrict_join_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall x y c, rd_g (dg D) x c \/ rd_g (dg D) y c -> rd_g (dg D) (rd_join (djoin D) x y) c.
Proof.
  intros V D HD [[a m1]|] [[b m2]|] c H; simpl in *; try exact I.
  destruct H as [H | H]; [apply (ok_join_l D HD); exact H | apply (ok_join_r D HD); exact H].
Qed.

Theorem restrict_narrow_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall x y c, rd_g (dg D) x c -> rd_g (dg D) y c ->
  exists r, rd_narrow (dnarrow D) x y = Some r /\ rd_g (dg D) r c.
Proof.
  intros V D HD [[a m1]|] [[b m2]|] c Hx Hy; simpl in *;
    try (eexists; split; [reflexivity | assumption]).
  destruct (ok_narrow D HD a b c Hx Hy) as [r [E Hr]]. rewrite E.
  eexists. split; [reflexivity | exact Hr].
Qed.

Theorem restrict_incl_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall x y, rd_incl (dincl D) x y = true -> forall c, rd_g (dg D) x c -> rd_g (dg D) y c.
Proof.
  intros V D HD [[a m1]|] [[b m2]|] E c Hx; simpl in *; try exact I; try discriminate.
  exact (ok_incl D HD a b E c Hx).
Qed.

Theorem restrict_extract_sound : forall (V : ValDom) (D : Dom V), ValDomOk V -> DomOk D ->
  forall x c b, rd_g (dg D) x c -> rd_bound (dbound D) x b = true ->
  extract_ok (rd_extract (vtop V) (dextract D) x b) c b.
Proof.
  intros V D HV HD [[s m]|] c b Hx Hb; simpl in *.
  - destruct (is_read m).
    + exact (ok_extract D HD s c b Hx Hb).
    + exists (vtop V). split; [reflexivity | split; [apply (vok_top V HV) | exact I]].
  - exists (vtop V). split; [reflexivity | split; [apply (vok_top V HV) | exact I]].
Qed.

(** With an [AbsentTop] domain every base of every restricted state is
    readable (the condition missed for [cvalue], #105). *)
Theorem restrict_bound_absent_top : forall (V : ValDom) (D : Dom V),
  AbsentTop D -> forall x b, rd_bound (dbound D) x b = true.
Proof.
  intros V D H [[s m]|] b; simpl; [destruct (is_read m); [apply H | reflexivity] | reflexivity].
Qed.

Theorem restrict_assign_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall x c b srcs a v, rd_g (dg D) x c -> vg V a v ->
  exists r, rd_assign (dassign D) (dhavoc D) b srcs a x = Some r /\
            rd_g (dg D) r (cassign c b srcs v).
Proof.
  intros V D HD [[s m]|] c b srcs a v Hx Hv; simpl in *.
  - destruct (is_write m).
    + destruct (ok_assign D HD s c b srcs a v Hx Hv) as [s' [E Hs']]. rewrite E.
      eexists. split; [reflexivity | exact Hs'].
    + eexists. split; [reflexivity |]. simpl. unfold cassign.
      apply (ok_havoc D HD). exact Hx.
  - eexists. split; [reflexivity | exact I].
Qed.

Theorem restrict_havoc_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall x c b cl, rd_g (dg D) x c -> rd_g (dg D) (rd_map (dhavoc D b) x) (upd c b cl).
Proof.
  intros V D HD [[s m]|] c b cl Hx; simpl in *; [apply (ok_havoc D HD); exact Hx | exact I].
Qed.

Theorem restrict_assume_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall x c b a, rd_g (dg D) x c -> vg V a (cval c b) ->
  exists r, rd_transfer (dassume D b a) x = Some r /\ rd_g (dg D) r c.
Proof.
  intros V D HD [[s m]|] c b a Hx Ha; simpl in *.
  - destruct (is_write m).
    + destruct (ok_assume D HD s c b a Hx Ha) as [s' [E Hs']]. rewrite E.
      eexists. split; [reflexivity | exact Hs'].
    + eexists. split; [reflexivity | exact Hx].
  - eexists. split; [reflexivity | exact I].
Qed.

(** Scoping skipped without write permission is sound only when the
    domain has no fact on the variables entering or leaving scope. *)
Theorem restrict_scope_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall vs x c c', rd_g (dg D) x c -> agree_out vs c c' ->
  (forall s m, x = Some (s, m) -> is_write m = false -> unconstrained D vs s) ->
  rd_g (dg D) (rd_lift (denter D vs) x) c' /\ rd_g (dg D) (rd_lift (dleave D vs) x) c'.
Proof.
  intros V D HD vs [[s m]|] c c' Hx Hag Hu; simpl in *; [| split; exact I].
  destruct (is_write m) eqn:Ew; simpl.
  - split; [exact (ok_enter D HD vs s c c' Hx Hag) | exact (ok_leave D HD vs s c c' Hx Hag)].
  - pose proof (Hu s m eq_refl Ew c c' Hx Hag) as H. split; exact H.
Qed.

(** Concrete binding of the formals at a call. *)
Fixpoint bind_formals (c : cst) (fs : list (base_id * list base_id * Z)) : cst :=
  match fs with
  | [] => c
  | (f, srcs, v) :: rest => bind_formals (cassign c f srcs v) rest
  end.

Fixpoint start_formals {V : ValDom} (D : Dom V) (fs : list (base_id * list base_id * vt V))
    (s : ds D) : option (ds D) :=
  match fs with
  | [] => Some s
  | (f, srcs, a) :: rest =>
    match dassign D f srcs a s with
    | Some s' => start_formals D rest s'
    | None => None
    end
  end.

Fixpoint formals_ok {V : ValDom} (afs : list (base_id * list base_id * vt V))
    (cfs : list (base_id * list base_id * Z)) : Prop :=
  match afs, cfs with
  | [], [] => True
  | (f, srcs, a) :: r1, (f', srcs', v) :: r2 => f = f' /\ srcs = srcs' /\ vg V a v /\ formals_ok r1 r2
  | _, _ => False
  end.

Definition formal_bases (cfs : list (base_id * list base_id * Z)) : list base_id :=
  map (fun t => fst (fst t)) cfs.

Lemma bind_formals_agree : forall cfs c,
  agree_out (formal_bases cfs) c (bind_formals c cfs).
Proof.
  induction cfs as [| [[f srcs] v] rest IH]; intros c; simpl; [apply agree_out_refl |].
  intros b Hb. simpl in Hb. rewrite <- (IH (cassign c f srcs v) b (fun H => Hb (or_intror H))).
  unfold cassign. rewrite upd_other; [reflexivity |]. intro E. apply Hb. left. symmetry. exact E.
Qed.

Lemma start_formals_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall afs cfs s c, formals_ok afs cfs -> dg D s c ->
  exists s', start_formals D afs s = Some s' /\ dg D s' (bind_formals c cfs).
Proof.
  intros V D HD afs. induction afs as [| [[f srcs] a] r1 IH]; intros cfs s c Hf Hs.
  - destruct cfs; [| contradiction]. exists s. split; [reflexivity | exact Hs].
  - destruct cfs as [| [[f' srcs'] v] r2]; [contradiction |].
    destruct Hf as [E1 [E2 [Hv Hr]]]. subst f' srcs'. simpl.
    destruct (ok_assign D HD s c f srcs a v Hs Hv) as [s1 [E Hs1]]. rewrite E.
    exact (IH r2 s1 _ Hr Hs1).
Qed.

(** Soundness of [Restrict.start_call]: the callee state covers the
    concrete state with formals bound, for every combination of caller
    and callee modes.  Without write permission the domain state is kept
    as is, which is sound only if it has no fact on the formals. *)
Theorem restrict_start_call_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall fm kf (start : ds D -> option (ds D)) cfs starting x c,
  (forall s c0, dg D s c0 -> exists s', start s = Some s' /\ dg D s' (bind_formals c0 cfs)) ->
  rd_g (dg D) x c ->
  (forall c0, dg D starting c0) ->
  (forall s pm, x = Some (s, pm) -> unconstrained D (formal_bases cfs) s) ->
  unconstrained D (formal_bases cfs) starting ->
  exists r,
    rd_start_call fm kf start (denter D (formal_bases cfs)) starting x = Some r /\
    rd_g (dg D) r (bind_formals c cfs).
Proof.
  intros V D HD fm kf start cfs starting x c Hf Hx Hst Hux Hust.
  assert (Hag := bind_formals_agree cfs c).
  assert (Hwith : forall prev nm s, dg D s c -> unconstrained D (formal_bases cfs) s ->
    exists r, rd_start_with start (denter D (formal_bases cfs)) prev nm s = Some r /\
              rd_g (dg D) r (bind_formals c cfs)).
  { intros prev nm s Hs Hu. unfold rd_start_with.
    destruct (is_write nm).
    - destruct prev as [pm|].
      + destruct (is_write pm).
        * destruct (Hf s c Hs) as [s' [E Hs']].
          rewrite E. eexists. split; [reflexivity | exact Hs'].
        * eexists. split; [reflexivity |]. exact (ok_enter D HD _ s c _ Hs Hag).
      + eexists. split; [reflexivity |]. exact (ok_enter D HD _ s c _ Hs Hag).
    - eexists. split; [reflexivity |]. exact (Hu c _ Hs Hag). }
  unfold rd_start_call.
  destruct x as [[s pm]|]; simpl in Hx; destruct (mode_lookup fm kf) as [nm|].
  - exact (Hwith (Some pm) nm s Hx (Hux s pm eq_refl)).
  - exact (Hwith (Some pm) _ s Hx (Hux s pm eq_refl)).
  - exact (Hwith None nm starting (Hst c) Hust).
  - eexists. split; [reflexivity | exact I].
Qed.

Theorem restrict_finalize_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall pre post c0 c1, rd_g (dg D) pre c0 -> rd_g (dg D) post c1 ->
  exists r, rd_finalize (dfinalize D) pre post = Some r /\ rd_g (dg D) r c1.
Proof.
  intros V D HD [[p pm]|] [[q qm]|] c0 c1 Hp Hq; simpl in *;
    try (eexists; split; [reflexivity | exact I]).
  destruct (is_write qm).
  - destruct (ok_finalize D HD p q c0 c1 Hp Hq) as [r [E Hr]]. rewrite E.
    eexists. split; [reflexivity | exact Hr].
  - eexists. split; [reflexivity | exact Hq].
Qed.

Theorem restrict_filter_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall bs x c, rd_g (dg D) x c -> rd_g (dg D) (rd_map (dfilter D bs) x) c.
Proof.
  intros V D HD bs [[s m]|] c Hx; simpl in *; [exact (ok_filter D HD bs s c Hx) | exact I].
Qed.

Theorem restrict_reuse_sound : forall (V : ValDom) (D : Dom V), DomOk D ->
  forall bs cur out ci co, rd_g (dg D) cur ci -> rd_g (dg D) out co -> agree_out bs ci co ->
  rd_g (dg D) (rd_reuse (dreuse D) bs cur out) co.
Proof.
  intros V D HD bs [[u m]|] [[o mo]|] ci co Hc Ho Hag; simpl in *; try exact I.
  exact (ok_reuse D HD bs u o ci co Hc Ho Hag).
Qed.

(** ========================================================================= *)
(** Section 5: [Abstractions.Config.configure]                                *)
(** ========================================================================= *)

Record reg : Type := mk_reg {
  r_name : Z;
  r_enabled : bool;
  r_modes : option (list (Z * mode));
  r_absent_top : bool
}.

Definition cfg_entry : Type := (Z * option (list (Z * mode)))%type.

(** Upstream: every domain with a mode list is wrapped by [Restrict]; an
    enabled one also gets [(main, Mode.all)] in front. *)
Definition cfg_one_upstream (main : Z) (r : reg) : list cfg_entry :=
  match r_modes r with
  | None => if r_enabled r then [(r_name r, None)] else []
  | Some ms =>
    [(r_name r, Some (if r_enabled r then (main, mode_all) :: ms else ms))]
  end.

Definition cfg_configure_upstream (main : Z) (regs : list reg) : list cfg_entry :=
  flat_map (cfg_one_upstream main) regs.

(** Verified: a mode list on a domain that is not [AbsentTop] (cvalue) is
    a user error ([None]). *)
Definition cfg_configure_fixed (main : Z) (regs : list reg) : option (list cfg_entry) :=
  if existsb (fun r => match r_modes r with Some _ => negb (r_absent_top r) | None => false end) regs
  then None
  else Some (cfg_configure_upstream main regs).

Theorem cfg_fixed_wraps_only_absent_top : forall main regs out,
  cfg_configure_fixed main regs = Some out ->
  forall n ms, In (n, Some ms) out ->
  exists r, In r regs /\ r_name r = n /\ r_absent_top r = true.
Proof.
  intros main regs out E n ms Hin. unfold cfg_configure_fixed in E.
  destruct (existsb _ regs) eqn:Ex; [discriminate |]. inversion E; subst out. clear E.
  unfold cfg_configure_upstream in Hin. apply in_flat_map in Hin.
  destruct Hin as [r [Hr Hin]]. exists r. split; [exact Hr |].
  unfold cfg_one_upstream in Hin.
  destruct (r_modes r) as [ms'|] eqn:Em.
  - destruct Hin as [Hin | []]. inversion Hin; subst. split; [reflexivity |].
    destruct (r_absent_top r) eqn:Ea; [reflexivity |].
    exfalso. assert (H : existsb (fun r => match r_modes r with
                                   | Some _ => negb (r_absent_top r) | None => false end) regs = true).
    { apply existsb_exists. exists r. split; [exact Hr |]. rewrite Em, Ea. reflexivity. }
    congruence.
  - destruct (r_enabled r); [destruct Hin as [Hin | []]; discriminate | contradiction].
Qed.

Theorem cfg_fixed_agrees_upstream : forall main regs,
  (forall r, In r regs -> r_modes r = None \/ r_absent_top r = true) ->
  cfg_configure_fixed main regs = Some (cfg_configure_upstream main regs).
Proof.
  intros main regs H. unfold cfg_configure_fixed.
  destruct (existsb _ regs) eqn:Ex; [| reflexivity].
  apply existsb_exists in Ex. destruct Ex as [r [Hr E]].
  destruct (H r Hr) as [Hm | Ha]; [rewrite Hm in E; discriminate |].
  destruct (r_modes r); [rewrite Ha in E; discriminate | discriminate].
Qed.

(** The main function of an enabled restricted domain gets [Mode.all]. *)
Theorem cfg_main_mode_all : forall main r ms,
  r_enabled r = true -> r_modes r = Some ms ->
  cfg_one_upstream main r = [(r_name r, Some ((main, mode_all) :: ms))].
Proof. intros main r ms He Hm. unfold cfg_one_upstream. rewrite Hm, He. reflexivity. Qed.

(** ========================================================================= *)
(** Section 6: [Domain_lift.Make] over value conversions                      *)
(** ========================================================================= *)

Record conv_ok {VA VB : ValDom} (extend : vt VA -> vt VB) (restrict : vt VB -> vt VA) : Prop :=
  mk_conv_ok {
    conv_extend : forall a x, vg VA a x -> vg VB (extend a) x;
    conv_restrict : forall b x, vg VB b x -> vg VA (restrict b) x
  }.

Definition lift_extract {S A B : Type} (extend : A -> B) (ex : S -> base_id -> option A * status)
    (s : S) (b : base_id) : option B * status :=
  (match fst (ex s b) with Some a => Some (extend a) | None => None end, snd (ex s b)).

Definition lift_dom {VA VB : ValDom} (extend : vt VA -> vt VB) (restrict : vt VB -> vt VA)
    (D : Dom VA) : Dom VB :=
  mk_dom VB (ds D) (dg D) (dtop D) (djoin D) (dwiden D) (dnarrow D) (dincl D) (dbound D)
    (lift_extract extend (dextract D))
    (fun b srcs v s => dassign D b srcs (restrict v) s)
    (dhavoc D)
    (fun b v s => dassume D b (restrict v) s)
    (denter D) (dleave D) (dfinalize D) (drelate D) (dfilter D) (dreuse D).

Theorem lift_dom_ok : forall (VA VB : ValDom) extend restrict (D : Dom VA),
  conv_ok extend restrict -> DomOk D -> DomOk (lift_dom (VA := VA) (VB := VB) extend restrict D).
Proof.
  intros VA VB extend restrict D [Hext Hres] HD. constructor; simpl.
  - exact (ok_top D HD).
  - exact (ok_join_l D HD).
  - exact (ok_join_r D HD).
  - exact (ok_widen_l D HD).
  - exact (ok_widen_r D HD).
  - exact (ok_narrow D HD).
  - exact (ok_incl D HD).
  - intros s c b Hs Hb. destruct (ok_extract D HD s c b Hs Hb) as [a [E [Ha Hst]]].
    unfold lift_extract. rewrite E. exists (extend a). simpl.
    split; [reflexivity | split; [exact (Hext a _ Ha) | exact Hst]].
  - intros s c b srcs a v Hs Hv. exact (ok_assign D HD s c b srcs (restrict a) v Hs (Hres a v Hv)).
  - exact (ok_havoc D HD).
  - intros s c b a Hs Ha. exact (ok_assume D HD s c b (restrict a) Hs (Hres a _ Ha)).
  - exact (ok_enter D HD).
  - exact (ok_leave D HD).
  - exact (ok_finalize D HD).
  - exact (ok_filter D HD).
  - exact (ok_reuse D HD).
  - exact (ok_ext D HD).
Qed.

(** The identity conversion ([conversion_id], abstractions.ml:597-603). *)
Theorem conv_id_ok : forall (V : ValDom), conv_ok (VA := V) (VB := V) (fun a => a) (fun a => a).
Proof. intros V. constructor; intros; assumption. Qed.

(** Projection of the cvalue x sign product onto its interval component
    ([Value.Converter.restrict] / [extend] with [top] for the sign). *)
Theorem conv_cs_ival_ok :
  conv_ok (VA := vd_ival) (VB := vd_cs) (fun a => (a, sign_top)) fst.
Proof.
  constructor; simpl.
  - intros a x Ha. split; [exact Ha | apply (vok_top vd_sign vd_sign_ok)].
  - intros [a s] x [Ha _]. exact Ha.
Qed.
