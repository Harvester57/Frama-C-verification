(** * CtInline: [-inline-calls] annotations, formal copy-in and storage ([inline.ml])

    Model of [src/kernel/services/ast_transformations/inline.ml]:
    - logic labels: an annotation of the callee (code annotation, or
      callee contract turned into a statement contract) is evaluated in
      a label environment where [Pre] is the state at callee entry.
      Inlined in a caller, the copy is evaluated in the caller's label
      environment, where [Pre] is the caller's entry. Upstream copies
      the annotation with [Pre] unchanged ([inline.ml:56-158], no
      [vlogic_label] override, #247); [inline_fixed] rebinds [Pre] to a
      fresh label placed at the call site ([inline_pre_sound]).
    - preconditions: upstream turns the callee [requires] into a
      statement contract [IA_StmtContract] on the inlined block
      ([inline.ml:113-116]); neither Eva nor WP checks statement-contract
      [requires] (WP emits a skipped-specification warning; Eva skips
      them silently), so the checked call-site obligations disappear
      (#253). [inline_req_annot_fixed] emits them as checked assertions
      [IA_Assert] at the head of the block ([inline_requires_sound]).
    - formal copy-in and storage: the copy renames the callee's locals
      and formals with a fresh injective renaming ([inline_rename]),
      maps globals and statics to themselves ([inline.ml:73-76,152]),
      initializes each renamed formal from the call arguments before
      running the renamed callee body ([inline_call_stmt]), and executes
      in lockstep with the callee ([inline_copyin_sound],
      [inline_static_shared], [inline_locals_fresh]).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang CtClone.
Import ListNotations.
Open Scope Z_scope.

Inductive alabel : Type := APre | AHere | ALab (l : Z).

Inductive aterm : Type :=
  | TConst (z : Z)
  | TAt (x : ident) (l : alabel)
  | TAdd (a b : aterm).

Inductive apred : Type :=
  | ATrue
  | AEq (a b : aterm)
  | ALe (a b : aterm)
  | AAnd (p q : apred)
  | ANot (p : apred).

(** A label environment maps a label to a memory. *)
Definition lenv := alabel -> ident -> Z.

Fixpoint eval_t (E : lenv) (t : aterm) : Z :=
  match t with
  | TConst z => z
  | TAt x l => E l x
  | TAdd a b => eval_t E a + eval_t E b
  end.

Fixpoint eval_p (E : lenv) (p : apred) : bool :=
  match p with
  | ATrue => true
  | AEq a b => Z.eqb (eval_t E a) (eval_t E b)
  | ALe a b => Z.leb (eval_t E a) (eval_t E b)
  | AAnd p q => eval_p E p && eval_p E q
  | ANot p => negb (eval_p E p)
  end.

(** Label environment of the callee: [Pre] is the callee entry. *)
Definition callee_env (entry here : ident -> Z) (others : Z -> ident -> Z) : lenv :=
  fun l => match l with APre => entry | AHere => here | ALab k => others k end.

(** Label environment of the caller after inlining: [Pre] is the
    caller entry, [ALab L] the call site. *)
Definition caller_env (cpre callsite here : ident -> Z) (L : Z) (others : Z -> ident -> Z) : lenv :=
  fun l => match l with
           | APre => cpre
           | AHere => here
           | ALab k => if Z.eqb k L then callsite else others k
           end.

Definition rebind (L : Z) (l : alabel) : alabel := match l with APre => ALab L | l => l end.

Fixpoint rebind_t (L : Z) (t : aterm) : aterm :=
  match t with
  | TConst z => TConst z
  | TAt x l => TAt x (rebind L l)
  | TAdd a b => TAdd (rebind_t L a) (rebind_t L b)
  end.

Fixpoint inline_fixed (L : Z) (p : apred) : apred :=
  match p with
  | ATrue => ATrue
  | AEq a b => AEq (rebind_t L a) (rebind_t L b)
  | ALe a b => ALe (rebind_t L a) (rebind_t L b)
  | AAnd p q => AAnd (inline_fixed L p) (inline_fixed L q)
  | ANot p => ANot (inline_fixed L p)
  end.

Definition inline_upstream (L : Z) (p : apred) : apred := p.

Fixpoint labs_t (t : aterm) : list Z :=
  match t with
  | TConst _ => []
  | TAt _ (ALab k) => [k]
  | TAt _ _ => []
  | TAdd a b => labs_t a ++ labs_t b
  end.

Fixpoint labs_p (p : apred) : list Z :=
  match p with
  | ATrue => []
  | AEq a b | ALe a b => labs_t a ++ labs_t b
  | AAnd p q => labs_p p ++ labs_p q
  | ANot p => labs_p p
  end.

Lemma rebind_t_sound : forall t cpre site here L others,
  ~ In L (labs_t t) ->
  eval_t (caller_env cpre site here L others) (rebind_t L t) = eval_t (callee_env site here others) t.
Proof.
  induction t as [z|x l|a IHa b IHb]; intros cpre site here L others F; simpl in *; auto.
  - destruct l as [| |k]; simpl; [rewrite Z.eqb_refl; reflexivity|reflexivity|].
    destruct (Z.eqb_spec k L); [subst; exfalso; apply F; left; reflexivity|reflexivity].
  - rewrite in_app_iff in F; rewrite IHa, IHb; auto.
Qed.

(** The inlined annotation has the meaning of the callee's annotation
    at the call site, whatever the caller's entry state. *)
Theorem inline_pre_sound : forall p cpre site here L others,
  ~ In L (labs_p p) ->
  eval_p (caller_env cpre site here L others) (inline_fixed L p) = eval_p (callee_env site here others) p.
Proof.
  induction p as [|a b|a b|p IHp q IHq|p IHp]; intros cpre site here L others F; simpl in *; auto;
    try (rewrite in_app_iff in F; rewrite !rebind_t_sound by tauto; reflexivity).
  - rewrite in_app_iff in F; rewrite IHp, IHq by tauto; reflexivity.
  - rewrite IHp by auto; reflexivity.
Qed.

(** ** Preconditions of the inlined call *)

(** Distinguishes checked code assertions [IA_Assert] from statement
    contracts [IA_StmtContract] (emitted by [inline.ml:113-116], which
    Eva ignores silently and WP skips). *)
Inductive inlined_annot : Type :=
  | IA_Assert (p : apred)
  | IA_StmtContract (p : apred).

Fixpoint checked_annots (xs : list inlined_annot) : list apred :=
  match xs with
  | [] => []
  | IA_Assert p :: r => p :: checked_annots r
  | IA_StmtContract _ :: r => checked_annots r
  end.

Definition inline_req_annot_fixed (L : Z) (reqs : list apred) : list inlined_annot :=
  map (fun p => IA_Assert (inline_fixed L p)) reqs.

Definition inline_req_annot_upstream (L : Z) (reqs : list apred) : list inlined_annot :=
  map (fun p => IA_StmtContract (inline_upstream L p)) reqs.

(** Obligations a statement list leaves to the analyzers: the checked
    assertions it emits, evaluated in the caller's environment. *)
Definition obligations (E : lenv) (asserts : list apred) : bool := forallb (eval_p E) asserts.

Definition inline_req_fixed (L : Z) (reqs : list apred) : list apred :=
  checked_annots (inline_req_annot_fixed L reqs).

Definition inline_req_upstream (L : Z) (reqs : list apred) : list apred :=
  checked_annots (inline_req_annot_upstream L reqs).

Lemma checked_fixed_eq : forall L reqs,
  checked_annots (inline_req_annot_fixed L reqs) = map (inline_fixed L) reqs.
Proof. induction reqs as [|p r IH]; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma checked_upstream_nil : forall L reqs,
  checked_annots (inline_req_annot_upstream L reqs) = [].
Proof. induction reqs as [|p r IH]; simpl; auto. Qed.

(** The obligations kept by the inlined block are exactly the callee's
    preconditions at the call site (where [Pre] and [Here] coincide). *)
Theorem inline_requires_sound : forall reqs cpre site L others,
  (forall p, In p reqs -> ~ In L (labs_p p)) ->
  obligations (caller_env cpre site site L others) (inline_req_fixed L reqs) =
  forallb (eval_p (callee_env site site others)) reqs.
Proof.
  intros reqs cpre site L others F; unfold obligations, inline_req_fixed; rewrite checked_fixed_eq.
  induction reqs as [|p r IH]; simpl; auto.
  rewrite inline_pre_sound by (apply F; left; reflexivity).
  rewrite IH; auto. intros q I; apply F; right; exact I.
Qed.

(** ** Storage and formal copy-in of the inlined body ([inline.ml:70-120,152]) *)

Definition inline_rename (locals : list ident) (fresh : ident -> ident) (x : ident) : ident :=
  if existsb (Z.eqb x) locals then fresh x else x.

Theorem inline_static_shared : forall locals fresh x,
  ~ In x locals -> inline_rename locals fresh x = x.
Proof.
  intros locals fresh x N; unfold inline_rename.
  destruct (existsb (Z.eqb x) locals) eqn:E; auto.
  apply existsb_exists in E; destruct E as (y & I & Ey); apply Z.eqb_eq in Ey; subst; contradiction.
Qed.

Theorem inline_locals_fresh : forall locals fresh caller x y,
  (forall a b, fresh a = fresh b -> a = b) ->
  (forall a, In a locals -> ~ In (fresh a) caller) ->
  In x locals -> (In y locals -> x <> y -> inline_rename locals fresh x <> inline_rename locals fresh y) /\
  ~ In (inline_rename locals fresh x) caller.
Proof.
  intros locals fresh caller x y Inj Fr Ix.
  assert (Rx : inline_rename locals fresh x = fresh x).
  { unfold inline_rename; destruct (existsb (Z.eqb x) locals) eqn:E; auto.
    exfalso; rewrite <- Bool.not_true_iff_false in E; apply E, existsb_exists; exists x; split; auto; apply Z.eqb_refl. }
  split.
  - intros Iy D. rewrite Rx.
    assert (Ry : inline_rename locals fresh y = fresh y).
    { unfold inline_rename; destruct (existsb (Z.eqb y) locals) eqn:E; auto.
      exfalso; rewrite <- Bool.not_true_iff_false in E; apply E, existsb_exists; exists y; split; auto; apply Z.eqb_refl. }
    rewrite Ry; intro Q; apply D, Inj, Q.
  - rewrite Rx; apply Fr; exact Ix.
Qed.

(** Formal copy-in + renamed callee body in [CtLang]: binds formal [f]
    (renamed via [ren]) to argument expression [arg], then executes
    [ren_s ren body]. *)
Definition inline_call_stmt (ren : ident -> ident) (f : ident) (arg : pexpr) (body : stmt) : stmt :=
  SBlock [([], SSet (ren f) (PConst 0 KInt) arg); ([], ren_s ren body)].

Theorem inline_copyin_sound : forall tenv tenv' oracle ren f arg body fuel st_caller v k o st_callee',
  (forall x y, ren x = ren y -> x = y) ->
  (forall x, tenv' (ren x) = tenv x) ->
  peval tenv' (st_mem st_caller) arg = Some (v, k) ->
  let m_callee := upd (fun x o => st_mem st_caller (ren x) o) f 0 (conv (tenv f) v) in
  exec tenv oracle fuel body (mkState m_callee (st_trace st_caller)) = Some (o, st_callee') ->
  exists n2 st_out,
    exec tenv' oracle n2 (inline_call_stmt ren f arg body) st_caller = Some (o, st_out) /\
    st_trace st_out = st_trace st_callee' /\
    (forall x off, st_mem st_out (ren x) off = st_mem st_callee' x off).
Proof.
  intros tenv tenv' oracle ren f arg body fuel st_caller v k o st_callee' Hinj Hk Harg m_callee Hexec.
  set (m1 := upd (st_mem st_caller) (ren f) 0 (conv (tenv' (ren f)) v)).
  assert (HR : R ren m_callee m1).
  { intros x off; unfold m_callee, m1; rewrite Hk.
    destruct (Z.eqb_spec x f) as [->|Ne].
    - destruct (Z.eqb_spec off 0) as [->|No]; [rewrite !upd_same; reflexivity|rewrite !upd_other by auto; reflexivity].
    - assert (Nren : ren x <> ren f) by (intro Q; apply Ne, Hinj, Q).
      rewrite !upd_other by auto; reflexivity. }
  destruct (clone_sound tenv tenv' oracle ren Hinj Hk fuel body
              (mkState m_callee (st_trace st_caller)) o st_callee'
              (mkState m1 (st_trace st_caller)) Hexec HR eq_refl)
    as (st_out & Hbody & Hrout & Htout).
  set (B := ([([], SSet (ren f) (PConst 0 KInt) arg); ([], ren_s ren body)] : list item)).
  assert (E1 : exec tenv' oracle 1 (SSet (ren f) (PConst 0 KInt) arg) st_caller =
               Some (ONormal, mkState m1 (st_trace st_caller))).
  { simpl; change (wrap_s 32 0) with 0; rewrite Harg; reflexivity. }
  assert (E2 : exec_items tenv' oracle (S (S fuel)) B [([], ren_s ren body)] (mkState m1 (st_trace st_caller)) =
               Some (o, st_out)).
  { change (exec_items tenv' oracle (S (S fuel)) B [([], ren_s ren body)] (mkState m1 (st_trace st_caller))) with
      (match exec tenv' oracle (S fuel) (ren_s ren body) (mkState m1 (st_trace st_caller)) with
       | Some (ONormal, st') => exec_items tenv' oracle (S fuel) B [] st'
       | Some (OGoto l, st') =>
           match find_label l B with Some r' => exec_items tenv' oracle (S fuel) B r' st' | None => Some (OGoto l, st') end
       | res => res
       end).
    rewrite (exec_mono tenv' oracle _ _ _ _ Hbody (S fuel) ltac:(lia)); destruct o; simpl; auto. }
  exists (S (S (S (S fuel)))), st_out; repeat split; try assumption.
  unfold inline_call_stmt; fold B.
  replace (exec tenv' oracle (S (S (S (S fuel)))) (SBlock B) st_caller)
    with (exec_items tenv' oracle (S (S (S fuel))) B B st_caller) by reflexivity.
  replace (exec_items tenv' oracle (S (S (S fuel))) B B st_caller)
    with (exec_items tenv' oracle (S (S fuel)) B [([], ren_s ren body)] (mkState m1 (st_trace st_caller))); [exact E2|].
  symmetry.
  replace (exec_items tenv' oracle (S (S (S fuel))) B B st_caller)
    with (match exec tenv' oracle (S (S fuel)) (SSet (ren f) (PConst 0 KInt) arg) st_caller with
          | Some (ONormal, st') => exec_items tenv' oracle (S (S fuel)) B [([], ren_s ren body)] st'
          | Some (OGoto l, st') =>
              match find_label l B with Some r' => exec_items tenv' oracle (S (S fuel)) B r' st' | None => Some (OGoto l, st') end
          | res => res
          end) by (unfold B at 2; reflexivity).
  rewrite (exec_mono tenv' oracle 1 _ _ _ E1 (S (S fuel)) ltac:(lia)); reflexivity.
Qed.
