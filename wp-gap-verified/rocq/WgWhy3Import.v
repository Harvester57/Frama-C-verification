(** * WgWhy3Import: Definitions, LogicBuiltins, driver, and Why3Import soundness

    Frama-C 35.0~~dev (Bromine):
    - [plugins/wp/src/Definitions.ml] ([Trigger.of_term], [Trigger.vars]
      variable coverage)
    - [plugins/wp/src/LogicBuiltins.ml] & [plugins/wp/src/driver.ml]
      (builtin kind resolution and [driver.ml:61] [BOOLEAN -> A] vs [B]
      mismatch)
    - [plugins/wp/src/Why3Import.ml] ([lt_of_ts] memoization bug at lines
      153-169 caching empty [LTsum []] when a datatype is referenced before
      [Ddata], and [Range]/[Float] bound erasure at line 162).

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

Ltac wg_wi_splits :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ========================================================================= *)
(* Section 1: Definitions.ml (Trigger.of_term & Trigger.vars coverage)       *)
(* ========================================================================= *)

Unset Elimination Schemes.
Inductive def_expr : Type :=
  | DEVar (x : nat)
  | DEConst (z : Z)
  | DEApp (f : nat) (args : list def_expr).

Inductive def_trigger : Type :=
  | DTAny
  | DTVar (x : nat)
  | DTApp (f : nat) (args : list def_trigger).
Set Elimination Schemes.

Fixpoint trigger_of_expr (e : def_expr) : def_trigger :=
  match e with
  | DEVar x => DTVar x
  | DEConst _ => DTAny
  | DEApp f args => DTApp f (map trigger_of_expr args)
  end.

Fixpoint expr_vars (e : def_expr) : list nat :=
  match e with
  | DEVar x => [x]
  | DEConst _ => []
  | DEApp _ args => flat_map expr_vars args
  end.

Fixpoint trigger_vars (t : def_trigger) : list nat :=
  match t with
  | DTAny => []
  | DTVar x => [x]
  | DTApp _ args => flat_map trigger_vars args
  end.

Theorem definitions_trigger_vars_exact : forall e : def_expr,
  trigger_vars (trigger_of_expr e) = expr_vars e.
Proof.
  fix IH 1. intros [x | z | f args]; cbn; [reflexivity | reflexivity|].
  induction args as [|a tl IHtl]; cbn; [reflexivity|].
  rewrite IH, IHtl. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: LogicBuiltins.ml & driver.ml (kind resolution & BOOLEAN bug)   *)
(* ========================================================================= *)

Inductive lb_kind : Type :=
  | KB
  | KZ
  | KR
  | KI (bits : Z)
  | KF (bits : Z)
  | KA.

Definition lb_kind_eqb (a b : lb_kind) : bool :=
  match a, b with
  | KB, KB | KZ, KZ | KR, KR | KA, KA => true
  | KI w1, KI w2 | KF w1, KF w2 => Z.eqb w1 w2
  | _, _ => false
  end.

Lemma lb_kind_eqb_spec : forall a b, lb_kind_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn;
    try (split; intros _; reflexivity);
    try (split; discriminate);
    (rewrite Z.eqb_eq; split; [intros ->; reflexivity | intros E; injection E; auto]).
Qed.

Fixpoint lb_kinds_eqb (l1 l2 : list lb_kind) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: t1, y :: t2 => lb_kind_eqb x y && lb_kinds_eqb t1 t2
  | _, _ => false
  end.

Lemma lb_kinds_eqb_spec : forall l1 l2, lb_kinds_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|x t1 IH]; intros [|y t2]; cbn;
    try (split; intros _; reflexivity); try (split; discriminate).
  rewrite Bool.andb_true_iff, lb_kind_eqb_spec, IH.
  split; [intros [-> ->]; reflexivity | intros E; injection E; auto].
Qed.

Inductive acsl_type : Type :=
  | ATBool
  | ATInt
  | ATReal
  | ATCInt (bits : Z)
  | ATCFloat (bits : Z)
  | ATOther.

(** [LogicBuiltins.lkind] ([LogicBuiltins.ml:46-53]). *)
Definition lkind_of_acsl (t : acsl_type) : lb_kind :=
  match t with
  | ATBool => KB
  | ATInt => KZ
  | ATReal => KR
  | ATCInt w => KI w
  | ATCFloat w => KF w
  | ATOther => KA
  end.

(** Upstream [driver.ml:58-66]: maps [BOOLEAN -> A] instead of [B]. *)
Definition driver_kind_upstream (t : acsl_type) : lb_kind :=
  match t with
  | ATBool => KA
  | ATInt => KZ
  | ATReal => KR
  | ATCInt w => KI w
  | ATCFloat w => KF w
  | ATOther => KA
  end.

Definition driver_kind_fixed (t : acsl_type) : lb_kind :=
  lkind_of_acsl t.

Definition driver_table := list (nat * list lb_kind * nat).

Fixpoint driver_lookup (tbl : driver_table) (name : nat) (ks : list lb_kind) : option nat :=
  match tbl with
  | [] => None
  | (n, sig_ks, link) :: tl =>
      if Nat.eqb name n && lb_kinds_eqb ks sig_ks
      then Some link
      else driver_lookup tl name ks
  end.

Definition driver_register (kind_fn : acsl_type -> lb_kind)
  (tbl : driver_table) (name : nat) (args : list acsl_type) (link : nat) : driver_table :=
  (name, map kind_fn args, link) :: tbl.

Theorem driver_fixed_lookup_sound : forall tbl name args link,
  driver_lookup (driver_register driver_kind_fixed tbl name args link)
                name (map lkind_of_acsl args) = Some link.
Proof.
  intros tbl name args link. unfold driver_register. cbn.
  rewrite Nat.eqb_refl.
  assert (Heq : lb_kinds_eqb (map lkind_of_acsl args) (map driver_kind_fixed args) = true).
  { apply lb_kinds_eqb_spec. reflexivity. }
  rewrite Heq. reflexivity.
Qed.

Theorem driver_boolean_mismatch_witness :
  driver_lookup (driver_register driver_kind_upstream [] 1%nat [ATBool] 42%nat)
                1%nat (map lkind_of_acsl [ATBool]) = None /\
  driver_lookup (driver_register driver_kind_fixed [] 1%nat [ATBool] 42%nat)
                1%nat (map lkind_of_acsl [ATBool]) = Some 42%nat.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: Why3Import.ml (Ddata ordering cache bug & Range/Float erasure) *)
(* ========================================================================= *)

Unset Elimination Schemes.
Inductive w3_ty : Type :=
  | W3Int
  | W3Real
  | W3Bool
  | W3App (ts : nat) (args : list w3_ty).
Set Elimination Schemes.

Inductive w3_ts_def : Type :=
  | W3NoDef
  | W3Alias (ty : w3_ty)
  | W3Range (lo hi : Z)
  | W3Float (eb sb : Z).

Inductive w3_decl : Type :=
  | WDType (ts : nat) (def : w3_ts_def)
  | WDData (ts : nat) (ctors : list (nat * list w3_ty))
  | WDParam (ls : nat) (args : list w3_ty) (ret : option w3_ty).

Inductive acsl_tdef : Type :=
  | ATDNone
  | ATDSyn
  | ATDSum (ctors : list nat)
  | ATDRange (lo hi : Z)
  | ATDFloat (eb sb : Z).

Definition tenv_map := list (nat * acsl_tdef).

Fixpoint tenv_find (m : tenv_map) (ts : nat) : option acsl_tdef :=
  match m with
  | [] => None
  | (k, d) :: tl => if Nat.eqb ts k then Some d else tenv_find tl ts
  end.

Definition tenv_add_if_absent (m : tenv_map) (ts : nat) (d : acsl_tdef) : tenv_map :=
  match tenv_find m ts with
  | Some _ => m
  | None => (ts, d) :: m
  end.

Fixpoint tenv_upsert (m : tenv_map) (ts : nat) (d : acsl_tdef) : tenv_map :=
  match m with
  | [] => [(ts, d)]
  | (k, d0) :: tl =>
      if Nat.eqb ts k then (k, d) :: tl else (k, d0) :: tenv_upsert tl ts d
  end.

(** Collects all type symbols referenced inside a Why3 type. *)
Fixpoint w3_ty_refs (t : w3_ty) : list nat :=
  match t with
  | W3Int | W3Real | W3Bool => []
  | W3App ts args => ts :: flat_map w3_ty_refs args
  end.

Definition w3_tdef_upstream (def : w3_ts_def) (ctors : list nat) : acsl_tdef :=
  match def with
  | W3Range _ _ | W3Float _ _ => ATDNone
  | W3NoDef => ATDSum ctors
  | W3Alias _ => ATDSyn
  end.

Definition w3_tdef_fixed (def : w3_ts_def) (ctors : list nat) : acsl_tdef :=
  match def with
  | W3Range lo hi => ATDRange lo hi
  | W3Float eb sb => ATDFloat eb sb
  | W3NoDef => ATDSum ctors
  | W3Alias _ => ATDSyn
  end.

(** Upstream [Why3Import.ml:153-169, 228-244]:
    1. When a [WDParam] references a type [ts], [lt_of_ty] calls
       [lt_of_ts env menv ts []], caching [ATDSum []] in [env.tenv].
    2. When [WDData ts ctors] arrives later, [tenv_find] returns the cached
       [ATDSum []] and drops [ctors].
    3. [W3Range] and [W3Float] are erased to [ATDNone]. *)
Definition import_decl_upstream (m : tenv_map) (d : w3_decl) : tenv_map :=
  match d with
  | WDType ts def => tenv_add_if_absent m ts (w3_tdef_upstream def [])
  | WDData ts ctors => tenv_add_if_absent m ts (w3_tdef_upstream W3NoDef (map fst ctors))
  | WDParam _ args ret =>
      let refs := flat_map w3_ty_refs args ++
                  match ret with None => [] | Some r => w3_ty_refs r end in
      fold_left (fun acc ts => tenv_add_if_absent acc ts (ATDSum [])) refs m
  end.

Definition import_theory_upstream (decls : list w3_decl) : tenv_map :=
  fold_left import_decl_upstream decls [].

(** Fixed [Why3Import]:
    1. Upserts [WDType] and [WDData] definitions (never shadowed by an
       earlier forward-reference placeholder).
    2. Preserves [W3Range lo hi] and [W3Float eb sb] bounds. *)
Definition import_decl_fixed (m : tenv_map) (d : w3_decl) : tenv_map :=
  match d with
  | WDType ts def => tenv_upsert m ts (w3_tdef_fixed def [])
  | WDData ts ctors => tenv_upsert m ts (w3_tdef_fixed W3NoDef (map fst ctors))
  | WDParam _ args ret =>
      let refs := flat_map w3_ty_refs args ++
                  match ret with None => [] | Some r => w3_ty_refs r end in
      fold_left (fun acc ts => tenv_add_if_absent acc ts ATDNone) refs m
  end.

Definition import_theory_fixed (decls : list w3_decl) : tenv_map :=
  fold_left import_decl_fixed decls [].

Lemma tenv_find_upsert_eq : forall m ts d,
  tenv_find (tenv_upsert m ts d) ts = Some d.
Proof.
  induction m as [|[k d0] tl IH]; intros ts d; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec ts k) as [<- | Hne]; cbn.
    + rewrite Nat.eqb_refl. reflexivity.
    + destruct (Nat.eqb_spec ts k); [contradiction | apply IH].
Qed.

Lemma tenv_find_upsert_neq : forall m ts k d,
  ts <> k -> tenv_find (tenv_upsert m k d) ts = tenv_find m ts.
Proof.
  induction m as [|[k0 d0] tl IH]; intros ts k d Hne; cbn.
  - destruct (Nat.eqb_spec ts k); [contradiction | reflexivity].
  - destruct (Nat.eqb_spec k k0) as [<- | Hk]; cbn.
    + destruct (Nat.eqb_spec ts k); [contradiction | reflexivity].
    + destruct (Nat.eqb_spec ts k0); [reflexivity | apply IH, Hne].
Qed.

Lemma tenv_find_add_if_absent_some : forall m ts k d d',
  tenv_find m ts = Some d' ->
  tenv_find (tenv_add_if_absent m k d) ts = Some d'.
Proof.
  intros m ts k d d' H. unfold tenv_add_if_absent.
  destruct (tenv_find m k) as [dk|] eqn:Ek; [exact H|].
  cbn. destruct (Nat.eqb_spec ts k) as [<- | _]; [congruence | exact H].
Qed.

Lemma fold_add_if_absent_preserves : forall refs m ts d,
  tenv_find m ts = Some d ->
  tenv_find (fold_left (fun acc k => tenv_add_if_absent acc k ATDNone) refs m) ts = Some d.
Proof.
  induction refs as [|r tl IH]; intros m ts d H; cbn; [exact H|].
  apply IH, tenv_find_add_if_absent_some, H.
Qed.

Definition decl_defines_ts (ts : nat) (d : w3_decl) : Prop :=
  match d with
  | WDType k _ | WDData k _ => k = ts
  | WDParam _ _ _ => False
  end.

Lemma import_fixed_preserves_after : forall decls m ts d,
  tenv_find m ts = Some d ->
  (forall dl, In dl decls -> ~ decl_defines_ts ts dl) ->
  tenv_find (fold_left import_decl_fixed decls m) ts = Some d.
Proof.
  induction decls as [|dl tl IH]; intros m ts d Hm Hnd; cbn; [exact Hm|].
  apply IH.
  - assert (Hne : ~ decl_defines_ts ts dl) by (apply Hnd; left; reflexivity).
    destruct dl; cbn in *.
    + rewrite tenv_find_upsert_neq by (intro E; apply Hne; symmetry; exact E). exact Hm.
    + rewrite tenv_find_upsert_neq by (intro E; apply Hne; symmetry; exact E). exact Hm.
    + apply fold_add_if_absent_preserves, Hm.
  - intros dl' Hin. apply Hnd. right. exact Hin.
Qed.

Theorem why3import_fixed_preserves_ddata : forall pre post ts ctors,
  (forall dl, In dl post -> ~ decl_defines_ts ts dl) ->
  tenv_find (import_theory_fixed (pre ++ WDData ts ctors :: post)) ts =
  Some (ATDSum (map fst ctors)).
Proof.
  intros pre post ts ctors Hnd. unfold import_theory_fixed.
  rewrite fold_left_app. cbn [fold_left import_decl_fixed w3_tdef_fixed].
  apply import_fixed_preserves_after; [apply tenv_find_upsert_eq | exact Hnd].
Qed.

Theorem why3import_fixed_preserves_range : forall pre post ts lo hi,
  (forall dl, In dl post -> ~ decl_defines_ts ts dl) ->
  tenv_find (import_theory_fixed (pre ++ WDType ts (W3Range lo hi) :: post)) ts =
  Some (ATDRange lo hi).
Proof.
  intros pre post ts lo hi Hnd. unfold import_theory_fixed.
  rewrite fold_left_app. cbn [fold_left import_decl_fixed w3_tdef_fixed].
  apply import_fixed_preserves_after; [apply tenv_find_upsert_eq | exact Hnd].
Qed.

Definition theory_fwd_ddata : list w3_decl :=
  [ WDParam 1%nat [W3App 10%nat []] None;
    WDData 10%nat [(100%nat, []); (101%nat, [])] ].

Definition theory_range_type : list w3_decl :=
  [ WDType 20%nat (W3Range 0 255) ].

Theorem why3import_upstream_bugs_witness :
  tenv_find (import_theory_upstream theory_fwd_ddata) 10%nat = Some (ATDSum []) /\
  tenv_find (import_theory_fixed theory_fwd_ddata) 10%nat = Some (ATDSum [100%nat; 101%nat]) /\
  tenv_find (import_theory_upstream theory_range_type) 20%nat = Some ATDNone /\
  tenv_find (import_theory_fixed theory_range_type) 20%nat = Some (ATDRange 0 255).
Proof. wg_wi_splits; reflexivity. Qed.

(** [Why3Import.ml:155-169] (#428 [why3import_recursive_ddata]):
    In [lt_of_ts], upstream evaluates [List.map (cli_of_constr ...) cs] BEFORE
    inserting [ts] into [env.tenv]. For a recursive datatype
    ([type tree = Leaf | Node tree tree]), [cli_of_constr] recursively calls
    [lt_of_ts] on [ts] while [ts] is still absent from [env.tenv], creating a
    duplicate [lti] entry (and crashing/aborting Frama-C).
    Fixed inserts [ts] into [env.tenv] BEFORE visiting constructor argument types. *)
Fixpoint rec_ddata_entries_upstream (fuel : nat) (ts : nat) (ctor_arg_ts : list nat)
  (seen : list nat) : list nat :=
  if existsb (Nat.eqb ts) seen then seen
  else
    match fuel with
    | O => ts :: seen
    | S k =>
        (* Upstream visits constructor arg types BEFORE adding [ts] to [seen]! *)
        let seen' :=
          fold_left (fun acc t => rec_ddata_entries_upstream k t [] acc) ctor_arg_ts seen in
        ts :: seen'
    end.

Definition rec_ddata_entries_fixed (ts : nat) (ctor_arg_ts : list nat)
  (seen : list nat) : list nat :=
  if existsb (Nat.eqb ts) seen then seen
  else
    let seen0 := ts :: seen in
    fold_left
      (fun acc t => if existsb (Nat.eqb t) acc then acc else t :: acc)
      ctor_arg_ts seen0.

Fixpoint count_nat (x : nat) (l : list nat) : nat :=
  match l with
  | [] => 0%nat
  | y :: tl => (if Nat.eqb x y then 1%nat else 0%nat) + count_nat x tl
  end.

Lemma rec_ddata_fixed_no_dup_fold : forall args acc x,
  (count_nat x acc <= 1)%nat ->
  (count_nat x (fold_left (fun a t => if existsb (Nat.eqb t) a then a else t :: a) args acc) <= 1)%nat.
Proof.
  induction args as [|t tl IH]; intros acc x Hc; cbn; [exact Hc|].
  apply IH. destruct (existsb (Nat.eqb t) acc) eqn:Ex; [exact Hc|].
  cbn. destruct (Nat.eqb_spec x t) as [<- | _]; [|exact Hc].
  assert (H0 : count_nat x acc = 0%nat).
  { clear IH Hc. induction acc as [|y atl IHa]; cbn in *; [reflexivity|].
    apply Bool.orb_false_iff in Ex as [Hne Ex'].
    rewrite Nat.eqb_neq in Hne.
    destruct (Nat.eqb_spec x y); [congruence | apply IHa, Ex']. }
  lia.
Qed.

Theorem why3import_rec_ddata_fixed_unique : forall ts ctor_arg_ts,
  count_nat ts (rec_ddata_entries_fixed ts ctor_arg_ts []) = 1%nat.
Proof.
  intros ts ctor_arg_ts. unfold rec_ddata_entries_fixed. cbn.
  assert (Hge : forall args acc,
            (1 <= count_nat ts acc)%nat ->
            (1 <= count_nat ts (fold_left (fun a t => if existsb (Nat.eqb t) a then a else t :: a) args acc))%nat).
  { induction args as [|t tl IH]; intros acc H; cbn; [exact H|].
    apply IH. destruct (existsb (Nat.eqb t) acc); [exact H|].
    cbn. destruct (Nat.eqb ts t); lia. }
  pose proof (Hge ctor_arg_ts [ts] ltac:(cbn; rewrite Nat.eqb_refl; lia)).
  pose proof (rec_ddata_fixed_no_dup_fold ctor_arg_ts [ts] ts ltac:(cbn; rewrite Nat.eqb_refl; lia)).
  lia.
Qed.

Theorem why3import_rec_ddata_bug_witness :
  count_nat 10%nat (rec_ddata_entries_upstream 2%nat 10%nat [10%nat; 10%nat] []) = 2%nat /\
  count_nat 10%nat (rec_ddata_entries_fixed 10%nat [10%nat; 10%nat] []) = 1%nat.
Proof. split; reflexivity. Qed.
