(* WbWhy3Export: the Why3 export path of Frama-C 35.0~~dev WP.
   - LogicUsage.compute_logicname (LogicUsage.ml:137-155) and the
     string-keyed symbol index of ExportWhy3 (overloaded logic functions);
   - Qed.Symbol.use / Why3.Theory.use_export of builtin theories
     (LogicBuiltins: int.MinMax / real.MinMax, int.Abs / real.Abs);
   - ExportWhy3.full_triggers / cc_trigger (ExportWhy3.ml:181-201);
   - Cfloat.parse_literal (Cfloat.ml:133-176) under the real model. *)

From Stdlib Require Import ZArith List Bool Lia String Ascii QArith.
From Stdlib Require Import DecimalString DecimalNat.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Overloaded logic symbols                                             *)
(* ------------------------------------------------------------------ *)

(* A logic symbol: its ACSL name and a unique id (overloads share the
   name). Its definition is a function on integers. *)
Record lsym : Type := mkLsym { lname : string; luid : nat }.

Definition lsym_eqb (a b : lsym) : bool :=
  String.eqb (lname a) (lname b) && Nat.eqb (luid a) (luid b).

Definition nat2str (k : nat) : string := NilEmpty.string_of_uint (Nat.to_uint k).

Lemma nat2str_inj : forall a b, nat2str a = nat2str b -> a = b.
Proof.
  intros a b H. unfold nat2str in H.
  apply (f_equal NilEmpty.uint_of_string) in H. rewrite !NilEmpty.usu in H.
  injection H; intros H'. apply (f_equal Nat.of_uint) in H'.
  rewrite !DecimalNat.Unsigned.of_to in H'. exact H'.
Qed.

(* Position (from 1) of a symbol in its overload group. *)
Fixpoint index_of (l : lsym) (g : list lsym) : nat :=
  match g with
  | [] => 0
  | x :: r => if lsym_eqb x l then 1 else S (index_of l r)
  end.

Definition group (db : list lsym) (l : lsym) : list lsym :=
  filter (fun x => String.eqb (lname x) (lname l)) db.

(* Why3 identifier: plain, or the k-th overload of a name. *)
Inductive wid : Type := WId (s : string) | WOver (s : string) (k : nat).

Definition logic_wid (db : list lsym) (l : lsym) : wid :=
  match group db l with
  | [] | [_] => WId (lname l)
  | g => WOver (lname l) (index_of l g)
  end.

(* LogicUsage.ml:147: Printf.sprintf "%s_%d_" base k. *)
Definition print_upstream (w : wid) : string :=
  match w with
  | WId s => s
  | WOver s k => s ++ "_" ++ nat2str k ++ "_"
  end.

(* Fix: a separator that is not an ACSL identifier character. *)
Definition print_fixed (w : wid) : string :=
  match w with
  | WId s => s
  | WOver s k => s ++ "'" ++ nat2str k
  end.

(* ACSL identifiers never contain a quote. *)
Fixpoint no_quote (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c r => negb (Ascii.eqb c "'"%char) && no_quote r
  end.

Lemma no_quote_app_inv : forall a b s t,
  no_quote a = true -> no_quote b = true ->
  (a ++ "'" ++ s = b ++ "'" ++ t)%string -> a = b /\ s = t.
Proof.
  induction a as [|c a IH]; intros b s t Ha Hb H; destruct b as [|d b]; simpl in *.
  - injection H; intros; subst. auto.
  - injection H; intros; subst. apply andb_prop in Hb. destruct Hb as [Hb _].
    rewrite Ascii.eqb_refl in Hb. discriminate.
  - injection H; intros; subst. apply andb_prop in Ha. destruct Ha as [Ha _].
    rewrite Ascii.eqb_refl in Ha. discriminate.
  - injection H as Hc Hr; subst d. apply andb_prop in Ha. apply andb_prop in Hb.
    destruct (IH b s t (proj2 Ha) (proj2 Hb) Hr) as [-> ->]. auto.
Qed.

Lemma no_quote_not_app : forall a b s,
  no_quote a = true -> a <> (b ++ "'" ++ s)%string.
Proof.
  induction a as [|c a IH]; intros b s Ha H; destruct b as [|d b]; simpl in *;
    try discriminate.
  - injection H; intros; subst. rewrite Ascii.eqb_refl in Ha. discriminate.
  - injection H as Hc Hr; subst d. apply andb_prop in Ha.
    exact (IH b s (proj2 Ha) Hr).
Qed.

(* The fixed printing is injective on identifiers built from ACSL names. *)
Theorem print_fixed_inj : forall w1 w2,
  (match w1 with WId s | WOver s _ => no_quote s = true end) ->
  (match w2 with WId s | WOver s _ => no_quote s = true end) ->
  print_fixed w1 = print_fixed w2 -> w1 = w2.
Proof.
  intros [s1|s1 k1] [s2|s2 k2] H1 H2 H; simpl in *.
  - subst. reflexivity.
  - exfalso. exact (no_quote_not_app s1 s2 _ H1 H).
  - exfalso. symmetry in H. exact (no_quote_not_app s2 s1 _ H2 H).
  - destruct (no_quote_app_inv s1 s2 _ _ H1 H2 H) as [-> Hk].
    apply nat2str_inj in Hk. subst. reflexivity.
Qed.

(* ExportWhy3 symbol index: string-keyed, the last definition wins. *)
Definition export_index (print : wid -> string) (db : list lsym)
  (defs : lsym -> Z -> Z) : list (string * (Z -> Z)) :=
  rev (map (fun l => (print (logic_wid db l), defs l)) db).

Fixpoint assoc_str {A} (k : string) (m : list (string * A)) : option A :=
  match m with
  | [] => None
  | (k', v) :: r => if String.eqb k k' then Some v else assoc_str k r
  end.

(* cc_lfun: the definition used for a call of symbol l. *)
Definition export_call (print : wid -> string) (db : list lsym)
  (defs : lsym -> Z -> Z) (l : lsym) (x : Z) : option Z :=
  match assoc_str (print (logic_wid db l)) (export_index print db defs) with
  | Some f => Some (f x)
  | None => None
  end.

(* The upstream collision, on the reproducer of #301: f(integer),
   f(real) and a user symbol f_1_. *)
Definition sym_f_int : lsym := mkLsym "f" 0.
Definition sym_f_real : lsym := mkLsym "f" 1.
Definition sym_f_1_ : lsym := mkLsym "f_1_" 2.
Definition overload_db : list lsym := [sym_f_int; sym_f_real; sym_f_1_].
Definition overload_defs (l : lsym) : Z -> Z :=
  match luid l with
  | O => fun x => x
  | S O => fun _ => 0
  | _ => fun x => x + 1
  end.

(* ------------------------------------------------------------------ *)
(* Builtin theory imports                                               *)
(* ------------------------------------------------------------------ *)

Record theory : Type := mkTheory { th_name : string; th_props : list string }.

(* Why3.Theory.use_export: every exported name enters the current scope;
   a duplicate is the Why3 error "Symbol ... is already defined". *)
Definition use_export (scope : list string) (th : theory) : option (list string) :=
  if existsb (fun p => existsb (String.eqb p) scope) (th_props th) then None
  else Some (scope ++ th_props th).

Fixpoint import_upstream (scope : list string) (ths : list theory) : option (list string) :=
  match ths with
  | [] => Some scope
  | th :: r =>
      match use_export scope th with
      | Some s => import_upstream s r
      | None => None
      end
  end.

(* Fix: `use` keeps the names qualified by their theory. *)
Definition use_qualified (scope : list (string * string)) (th : theory)
  : option (list (string * string)) :=
  let names := map (fun p => (th_name th, p)) (th_props th) in
  if existsb (fun q => existsb (fun r => String.eqb (fst q) (fst r) && String.eqb (snd q) (snd r)) scope)
       names then None
  else Some (scope ++ names).

Fixpoint import_fixed (scope : list (string * string)) (ths : list theory)
  : option (list (string * string)) :=
  match ths with
  | [] => Some scope
  | th :: r =>
      match use_qualified scope th with
      | Some s => import_fixed s r
      | None => None
      end
  end.

Lemma existsb_all_false : forall (A : Type) (f : A -> bool) l,
  (forall x, In x l -> f x = false) -> existsb f l = false.
Proof.
  intros A f l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). apply IH. intros; apply H; right; assumption.
Qed.

Lemma existsb_names_false : forall (scope : list (string * string)) n props,
  (forall q, In q scope -> fst q <> n) ->
  existsb (fun q => existsb (fun r => String.eqb (fst q) (fst r) && String.eqb (snd q) (snd r)) scope)
    (map (fun p => (n, p)) props) = false.
Proof.
  intros scope n props H. induction props as [|p props IH]; simpl; [reflexivity|].
  rewrite IH, orb_false_r. apply existsb_all_false. intros [a b] Hin. simpl.
  destruct (String.eqb_spec n a); [|reflexivity].
  subst. exfalso. apply (H (a, b) Hin). reflexivity.
Qed.

(* Theories with pairwise distinct names never clash once qualified. *)
Theorem import_fixed_total : forall ths scope,
  NoDup (map th_name ths) ->
  (forall q th, In q scope -> In th ths -> fst q <> th_name th) ->
  exists s, import_fixed scope ths = Some s.
Proof.
  induction ths as [|th r IH]; intros scope Hnd Hsc; simpl; [eauto|].
  unfold use_qualified. rewrite existsb_names_false.
  - inversion Hnd; subst. apply IH; [assumption|].
    intros q th' Hq Hth'. apply in_app_or in Hq. destruct Hq as [Hq|Hq].
    + apply Hsc; [assumption|right; assumption].
    + apply in_map_iff in Hq. destruct Hq as [p [Hp _]]. subst q. simpl.
      intros E. apply H1. rewrite E. apply in_map. assumption.
  - intros q Hq. apply (Hsc q th Hq). left. reflexivity.
Qed.

Definition th_int_minmax : theory := mkTheory "int.MinMax" ["max"; "min"; "Max_is_ge"; "Antisymm"]%string.
Definition th_real_minmax : theory := mkTheory "real.MinMax" ["max"; "min"; "Max_is_ge"; "Antisymm"]%string.

(* ------------------------------------------------------------------ *)
(* Triggers                                                             *)
(* ------------------------------------------------------------------ *)

Inductive trigger : Type :=
| TgAny
| TgVar (x : nat)
| TgGet (m k : trigger)
| TgSet (m k v : trigger)
| TgFun (f : string) (a : trigger).

(* A Why3 term (variable or symbol application). *)
Inductive wterm : Type :=
| WVar (x : nat)
| WApp1 (f : string) (a : wterm)
| WApp2 (f : string) (a b : wterm)
| WApp3 (f : string) (a b c : wterm).

Definition set_symbol_upstream : string := "mapMap.set".
Definition set_symbol_fixed : string := "map.Map.set".
Definition get_symbol : string := "map.Map.get".

Definition in_lib (lib : list string) (f : string) : bool := existsb (String.eqb f) lib.

(* ExportWhy3.cc_trigger: None is the Why3 failure (unknown library
   symbol, or "Unbound variable" at ExportWhy3.ml:193). *)
Fixpoint cc_trigger (setsym : string) (lib : list string) (bound : list nat)
  (t : trigger) : option wterm :=
  match t with
  | TgAny => None
  | TgVar x => if existsb (Nat.eqb x) bound then Some (WVar x) else None
  | TgGet m k =>
      if in_lib lib get_symbol then
        match cc_trigger setsym lib bound m, cc_trigger setsym lib bound k with
        | Some a, Some b => Some (WApp2 get_symbol a b)
        | _, _ => None
        end
      else None
  | TgSet m k v =>
      if in_lib lib setsym then
        match cc_trigger setsym lib bound m, cc_trigger setsym lib bound k,
              cc_trigger setsym lib bound v with
        | Some a, Some b, Some c => Some (WApp3 setsym a b c)
        | _, _, _ => None
        end
      else None
  | TgFun f a =>
      if in_lib lib f then
        match cc_trigger setsym lib bound a with
        | Some w => Some (WApp1 f w)
        | None => None
        end
      else None
  end.

Fixpoint tg_vars (t : trigger) : list nat :=
  match t with
  | TgAny => []
  | TgVar x => [x]
  | TgGet m k => tg_vars m ++ tg_vars k
  | TgSet m k v => tg_vars m ++ tg_vars k ++ tg_vars v
  | TgFun _ a => tg_vars a
  end.

Fixpoint tg_any (t : trigger) : bool :=
  match t with
  | TgAny => true
  | TgVar _ => false
  | TgGet m k => tg_any m || tg_any k
  | TgSet m k v => tg_any m || tg_any k || tg_any v
  | TgFun _ a => tg_any a
  end.

(* Symbols other than the map ones used by a trigger. *)
Fixpoint tg_funs (t : trigger) : list string :=
  match t with
  | TgAny | TgVar _ => []
  | TgGet m k => tg_funs m ++ tg_funs k
  | TgSet m k v => tg_funs m ++ tg_funs k ++ tg_funs v
  | TgFun f a => f :: tg_funs a
  end.

(* full_triggers: upstream drops only TgAny triggers; the fix also drops
   the triggers mentioning a variable that is no longer bound. *)
Definition scoped (bound : list nat) (t : trigger) : bool :=
  negb (tg_any t) && forallb (fun x => existsb (Nat.eqb x) bound) (tg_vars t).

Definition export_triggers_upstream (lib : list string) (bound : list nat)
  (ts : list trigger) : option (list wterm) :=
  fold_right (fun t acc =>
                match acc, cc_trigger set_symbol_upstream lib bound t with
                | Some ws, Some w => Some (w :: ws)
                | _, _ => None
                end)
             (Some []) (filter (fun t => negb (tg_any t)) ts).

Definition export_triggers_fixed (lib : list string) (bound : list nat)
  (ts : list trigger) : option (list wterm) :=
  fold_right (fun t acc =>
                match acc, cc_trigger set_symbol_fixed lib bound t with
                | Some ws, Some w => Some (w :: ws)
                | _, _ => None
                end)
             (Some []) (filter (scoped bound) ts).

(* The Why3 standard library loaded by WP (map.Map) plus user symbols. *)
Definition std_lib (user : list string) : list string :=
  get_symbol :: set_symbol_fixed :: user.

Lemma cc_trigger_fixed_total : forall user bound t,
  scoped bound t = true -> (forall f, In f (tg_funs t) -> In f user) ->
  exists w, cc_trigger set_symbol_fixed (std_lib user) bound t = Some w.
Proof.
  intros user bound t. unfold scoped.
  induction t; intros Hs Hf; simpl in Hs |- *.
  - discriminate.
  - rewrite andb_true_r in Hs. rewrite Hs. eauto.
  - apply andb_prop in Hs. destruct Hs as [Ha Hv].
    apply negb_true_iff, orb_false_iff in Ha. destruct Ha as [Ha1 Ha2].
    rewrite forallb_app in Hv. apply andb_prop in Hv. destruct Hv as [Hv1 Hv2].
    destruct IHt1 as [a Ea]; [rewrite Ha1, Hv1; reflexivity|intros; apply Hf; apply in_or_app; auto|].
    destruct IHt2 as [b Eb]; [rewrite Ha2, Hv2; reflexivity|intros; apply Hf; apply in_or_app; auto|].
    rewrite Ea, Eb. eauto.
  - apply andb_prop in Hs. destruct Hs as [Ha Hv].
    apply negb_true_iff, orb_false_iff in Ha. destruct Ha as [Ha Ha3].
    apply orb_false_iff in Ha. destruct Ha as [Ha1 Ha2].
    rewrite !forallb_app in Hv. apply andb_prop in Hv. destruct Hv as [Hv1 Hv].
    apply andb_prop in Hv. destruct Hv as [Hv2 Hv3].
    destruct IHt1 as [a Ea]; [rewrite Ha1, Hv1; reflexivity|intros; apply Hf; apply in_or_app; auto|].
    destruct IHt2 as [b Eb];
      [rewrite Ha2, Hv2; reflexivity|intros; apply Hf; apply in_or_app; right; apply in_or_app; auto|].
    destruct IHt3 as [c Ec];
      [rewrite Ha3, Hv3; reflexivity|intros; apply Hf; apply in_or_app; right; apply in_or_app; auto|].
    rewrite Ea, Eb, Ec. eauto.
  - destruct IHt as [a Ea]; [exact Hs|intros; apply Hf; right; assumption|].
    assert (Hin : in_lib user f = true).
    { apply existsb_exists. exists f. split; [apply Hf; left; reflexivity|apply String.eqb_refl]. }
    rewrite Hin, !orb_true_r, Ea. eauto.
Qed.

(* The fixed export never fails on the standard library. *)
Theorem export_triggers_fixed_total : forall user bound ts,
  (forall t f, In t ts -> In f (tg_funs t) -> In f user) ->
  exists ws, export_triggers_fixed (std_lib user) bound ts = Some ws.
Proof.
  intros user bound ts H. unfold export_triggers_fixed.
  induction ts as [|t ts IH]; simpl; [eauto|].
  destruct IH as [ws Ews]; [intros; apply (H t0); [right|]; assumption|].
  destruct (scoped bound t) eqn:Es; simpl; rewrite ?Ews; [|eauto].
  destruct (cc_trigger_fixed_total user bound t Es) as [w Ew];
    [intros; apply (H t); [left; reflexivity|assumption]|].
  rewrite Ew. eauto.
Qed.

(* The fixed export keeps exactly the scoped triggers. *)
Theorem export_triggers_fixed_scoped : forall lib bound ts ws,
  export_triggers_fixed lib bound ts = Some ws ->
  List.length ws = List.length (filter (scoped bound) ts).
Proof.
  intros lib bound ts. unfold export_triggers_fixed.
  induction (filter (scoped bound) ts) as [|t r IH]; intros ws H; simpl in *.
  - injection H; intros; subst. reflexivity.
  - destruct (fold_right _ (Some []) r) as [ws'|] eqn:E; [|discriminate].
    destruct (cc_trigger set_symbol_fixed lib bound t); [|discriminate].
    injection H; intros; subst. simpl. f_equal. apply IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Correctness of the fixed overload naming                             *)
(* ------------------------------------------------------------------ *)

Lemma lsym_eqb_eq : forall a b, lsym_eqb a b = true <-> a = b.
Proof.
  intros [s i] [t j]. unfold lsym_eqb; simpl.
  rewrite andb_true_iff, String.eqb_eq, Nat.eqb_eq. split.
  - intros [-> ->]. reflexivity.
  - intros H. injection H. auto.
Qed.

Lemma lsym_eqb_refl : forall a, lsym_eqb a a = true.
Proof. intros a. apply lsym_eqb_eq. reflexivity. Qed.

Lemma index_of_pos : forall l g, In l g -> (1 <= index_of l g)%nat.
Proof.
  intros l g H. induction g as [|x g IH]; simpl in *; [contradiction|].
  destruct (lsym_eqb x l) eqn:E; [lia|].
  destruct H as [H|H]; [subst; rewrite lsym_eqb_refl in E; discriminate|].
  specialize (IH H). lia.
Qed.

Lemma index_of_inj : forall a b g,
  In a g -> In b g -> index_of a g = index_of b g -> a = b.
Proof.
  intros a b g. induction g as [|x g IH]; intros Ha Hb H; simpl in *; [contradiction|].
  destruct (lsym_eqb x a) eqn:Ea; destruct (lsym_eqb x b) eqn:Eb.
  - apply lsym_eqb_eq in Ea. apply lsym_eqb_eq in Eb. congruence.
  - destruct Hb as [Hb|Hb]; [subst; rewrite lsym_eqb_refl in Eb; discriminate|].
    pose proof (index_of_pos b g Hb). lia.
  - destruct Ha as [Ha|Ha]; [subst; rewrite lsym_eqb_refl in Ea; discriminate|].
    pose proof (index_of_pos a g Ha). lia.
  - destruct Ha as [Ha|Ha]; [subst; rewrite lsym_eqb_refl in Ea; discriminate|].
    destruct Hb as [Hb|Hb]; [subst; rewrite lsym_eqb_refl in Eb; discriminate|].
    apply IH; [assumption|assumption|lia].
Qed.

Lemma group_in : forall db l, In l db -> In l (group db l).
Proof.
  intros db l H. unfold group. apply filter_In. split; [assumption|apply String.eqb_refl].
Qed.

Lemma group_same : forall db a b, lname a = lname b -> group db a = group db b.
Proof. intros db a b H. unfold group. rewrite H. reflexivity. Qed.

Lemma logic_wid_inj : forall db a b,
  In a db -> In b db -> logic_wid db a = logic_wid db b -> a = b.
Proof.
  intros db a b Ha Hb H.
  pose proof (group_in db a Ha) as Ga. pose proof (group_in db b Hb) as Gb.
  assert (En : lname a = lname b).
  { unfold logic_wid in H.
    destruct (group db a) as [|? [|? ?]]; destruct (group db b) as [|? [|? ?]];
      congruence. }
  unfold logic_wid in H. rewrite (group_same db a b En) in H, Ga.
  revert Ga Gb H. destruct (group db b) as [|x [|y r]]; intros Ga Gb H.
  - contradiction.
  - destruct Ga as [Ga|[]]. destruct Gb as [Gb|[]]. congruence.
  - injection H; intros Hk _. exact (index_of_inj a b _ Ga Gb Hk).
Qed.

(* Distinct ACSL symbols get distinct printed Why3 names. *)
Theorem print_fixed_names_distinct : forall db a b,
  (forall l, In l db -> no_quote (lname l) = true) ->
  In a db -> In b db ->
  print_fixed (logic_wid db a) = print_fixed (logic_wid db b) -> a = b.
Proof.
  intros db a b Hq Ha Hb H. apply (logic_wid_inj db a b Ha Hb).
  apply print_fixed_inj; [| |exact H].
  - unfold logic_wid. destruct (group db a) as [|? [|? ?]]; apply Hq; assumption.
  - unfold logic_wid. destruct (group db b) as [|? [|? ?]]; apply Hq; assumption.
Qed.

Lemma assoc_str_unique : forall {A} k (m : list (string * A)) v,
  (forall e, In e m -> fst e = k -> snd e = v) ->
  (exists e, In e m /\ fst e = k) -> assoc_str k m = Some v.
Proof.
  intros A k m v H [e [He Hk]].
  induction m as [|[k' v'] m IH]; simpl in *; [contradiction|].
  destruct (String.eqb_spec k k') as [E|E].
  - subst k'. f_equal. apply (H (k, v')); [left; reflexivity|reflexivity].
  - destruct He as [He|He]; [subst e; simpl in Hk; congruence|].
    apply IH; [|assumption]. intros e0 H0 H1. apply H; [right|]; assumption.
Qed.

(* Every call is exported with the definition of its own symbol. *)
Theorem export_call_fixed_spec : forall db defs l x,
  (forall l', In l' db -> no_quote (lname l') = true) -> In l db ->
  export_call print_fixed db defs l x = Some (defs l x).
Proof.
  intros db defs l x Hq Hl. unfold export_call.
  rewrite (assoc_str_unique _ _ (defs l)); [reflexivity| |].
  - intros [k f] He Hk. unfold export_index in He. rewrite <- in_rev in He.
    apply in_map_iff in He. destruct He as [l' [E Hl']].
    injection E; intros; subst. simpl in Hk. simpl.
    f_equal. exact (print_fixed_names_distinct db l' l Hq Hl' Hl Hk).
  - exists (print_fixed (logic_wid db l), defs l). split; [|reflexivity].
    unfold export_index. rewrite <- in_rev. apply in_map_iff. exists l. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Cfloat.parse_literal (real model)                                    *)
(* ------------------------------------------------------------------ *)

Open Scope char_scope.

Definition is_dec (c : ascii) : bool :=
  let n := nat_of_ascii c in (Nat.leb 48 n && Nat.leb n 57)%bool.

Definition hex_val (c : ascii) : option Z :=
  let n := nat_of_ascii c in
  if (Nat.leb 48 n && Nat.leb n 57)%bool then Some (Z.of_nat n - 48)%Z
  else if (Nat.leb 97 n && Nat.leb n 102)%bool then Some (Z.of_nat n - 87)%Z
  else if (Nat.leb 65 n && Nat.leb n 70)%bool then Some (Z.of_nat n - 55)%Z
  else None.

Definition is_hex (c : ascii) : bool :=
  match hex_val c with Some _ => true | None => false end.

Definition dec_val (c : ascii) : option Z :=
  if is_dec c then Some (Z.of_nat (nat_of_ascii c) - 48)%Z else None.

Fixpoint span (p : ascii -> bool) (l : list ascii) : list ascii * list ascii :=
  match l with
  | [] => ([], [])
  | c :: r => if p c then let (a, b) := span p r in (c :: a, b) else ([], l)
  end.

Fixpoint digits_val (base : Z) (val : ascii -> option Z) (acc : Z) (l : list ascii)
  : option Z :=
  match l with
  | [] => Some acc
  | c :: r =>
      match val c with
      | Some d => digits_val base val (base * acc + d)%Z r
      | None => None
      end
  end.

Definition qpow2 (e : Z) : Q :=
  if (0 <=? e)%Z then inject_Z (2 ^ e) else Qmake 1 (Z.to_pos (2 ^ (- e))).
Definition qpow10 (e : Z) : Q :=
  if (0 <=? e)%Z then inject_Z (10 ^ e) else Qmake 1 (Z.to_pos (10 ^ (- e))).

Definition is_suffix (c : ascii) : bool :=
  existsb (Ascii.eqb c) ["f"; "l"; "d"; "F"; "L"; "D"].

(* The re_float match only requires the remainder to end in [fldFLD]. *)
Definition suffix_ok (rest : list ascii) : bool :=
  match rest with
  | [] => true
  | _ => is_suffix (last rest " ")
  end.

Definition sign_of (l : list ascii) : Z * list ascii :=
  match l with
  | "-" :: r => ((-1)%Z, r)
  | "+" :: r => (1%Z, r)
  | _ => (1%Z, l)
  end.

(* Cfloat.parse_literal ~model:Real (Cfloat.ml:136-176): a decimal
   mantissa, an optional fraction and exponent, then the suffix test on
   whatever is left. A hexadecimal constant 0x... matches the mantissa
   "0" and leaves "x..." as the remainder. *)
Definition parse_upstream (s : list ascii) : option Q :=
  let (sg, r0) := sign_of s in
  let (mant, r1) := span is_dec r0 in
  let (dec, r2) :=
    match r1 with
    | "." :: r => span is_dec r
    | _ => ([], r1)
    end in
  let expo :=
    match r2 with
    | ("e" | "E") :: r =>
        let (es, r') := sign_of r in
        let (ed, r'') := span is_dec r' in
        match ed with
        | [] => None
        | _ =>
            match digits_val 10 dec_val 0 ed with
            | Some e => Some ((es * e)%Z, r'')
            | None => None
            end
        end
    | _ => Some (0%Z, r2)
    end in
  match expo with
  | None => None
  | Some (e, rest) =>
      if suffix_ok rest then
        match mant ++ dec with
        | [] => None
        | ds =>
            match digits_val 10 dec_val 0 ds with
            | Some d =>
                Some (inject_Z (sg * d) * qpow10 (e - Z.of_nat (List.length dec)))%Q
            | None => None
            end
        end
      else None
  end.

(* Fix: C99 hexadecimal floating constants (6.4.4.2), then the upstream
   decimal path. *)
Definition split_frac (r1 : list ascii) : list ascii * list ascii :=
  match r1 with
  | "." :: r => span is_hex r
  | _ => ([], r1)
  end.

Definition hex_suffix_ok (rest : list ascii) : bool :=
  match rest with
  | [] | ["f"] | ["F"] | ["l"] | ["L"] => true
  | _ => false
  end.

Definition parse_hex (sg : Z) (r : list ascii) : option Q :=
  let (mant, r1) := span is_hex r in
  let (frac, r2) := split_frac r1 in
  match r2 with
  | ("p" | "P") :: r3 =>
      let (es, r4) := sign_of r3 in
      let (ed, rest) := span is_dec r4 in
      match ed with
      | [] => None
      | _ =>
          match mant ++ frac with
          | [] => None
          | ds =>
              match digits_val 10 dec_val 0 ed, digits_val 16 hex_val 0 ds with
              | Some e, Some d =>
                  if hex_suffix_ok rest
                  then Some (inject_Z (sg * d)
                             * qpow2 (es * e - 4 * Z.of_nat (List.length frac)))%Q
                  else None
              | _, _ => None
              end
          end
      end
  | _ => None
  end.

Definition parse_fixed (s : list ascii) : option Q :=
  let (sg, r0) := sign_of s in
  match r0 with
  | "0" :: ("x" | "X") :: r => parse_hex sg r
  | _ => parse_upstream s
  end.

Definition sgn (b : bool) : Z := if b then (-1)%Z else 1%Z.

(* C99 value of a hexadecimal constant from its digit lists. *)
Definition hex_value (sg : Z) (hm hf : list ascii) (eneg : bool) (ed : list ascii)
  : option Q :=
  match digits_val 10 dec_val 0 ed, digits_val 16 hex_val 0 (hm ++ hf) with
  | Some e, Some d =>
      Some (inject_Z (sg * d)
            * qpow2 ((sgn eneg) * e - 4 * Z.of_nat (List.length hf)))%Q
  | _, _ => None
  end.

Definition frac_part (hf : list ascii) : list ascii :=
  match hf with [] => [] | _ => "." :: hf end.

Definition render_hex (neg : bool) (hm hf : list ascii) (eneg : bool) (ed sfx : list ascii)
  : list ascii :=
  (if neg then ["-"] else []) ++ "0" :: "x" :: hm ++ frac_part hf ++ "p" ::
  (if eneg then ["-"] else []) ++ ed ++ sfx.

Lemma span_app : forall p l r,
  forallb p l = true -> (match r with [] => True | c :: _ => p c = false end) ->
  span p (l ++ r) = (l, r).
Proof.
  intros p l r Hl Hr. induction l as [|c l IH].
  - destruct r as [|c r]; simpl in *; [reflexivity|rewrite Hr; reflexivity].
  - simpl in Hl. apply andb_prop in Hl. destruct Hl as [Hc Hl]. simpl.
    rewrite Hc, IH by assumption. reflexivity.
Qed.

Lemma split_frac_render : forall hf Y, forallb is_hex hf = true ->
  split_frac (frac_part hf ++ "p" :: Y) = (hf, "p" :: Y).
Proof.
  intros [|c hf] Y H; [reflexivity|].
  transitivity (span is_hex ((c :: hf) ++ "p" :: Y)); [reflexivity|].
  apply span_app; [assumption|reflexivity].
Qed.

Lemma sign_of_digit : forall c r, is_dec c = true -> sign_of (c :: r) = (1%Z, c :: r).
Proof.
  intros c r H. destruct c as [[] [] [] [] [] [] [] []];
    first [reflexivity | vm_compute in H; discriminate H].
Qed.

Lemma sign_of_exp : forall (eneg : bool) (ed rest : list ascii), ed <> [] -> forallb is_dec ed = true ->
  sign_of ((if eneg then ["-"] else []) ++ ed ++ rest)
  = ((sgn eneg), ed ++ rest).
Proof.
  intros [|] [|c ed] rest Hne Hd; [reflexivity|reflexivity|now elim Hne|].
  simpl in Hd. apply andb_prop in Hd.
  exact (sign_of_digit c (ed ++ rest) (proj1 Hd)).
Qed.

Definition hex_sfx : list (list ascii) := [[]; ["f"]; ["F"]; ["l"]; ["L"]].

Theorem parse_hex_spec : forall (sg : Z) (hm hf : list ascii) (eneg : bool) (ed sfx : list ascii),
  hm <> [] -> forallb is_hex hm = true -> forallb is_hex hf = true ->
  ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
  parse_hex sg (hm ++ frac_part hf ++ "p" :: (if eneg then ["-"] else []) ++ ed ++ sfx)
  = hex_value sg hm hf eneg ed.
Proof.
  intros sg hm hf eneg ed sfx Hm Hmh Hfh He Hed Hs. unfold parse_hex.
  rewrite span_app; [|exact Hmh|destruct hf; reflexivity].
  cbv beta iota.
  rewrite split_frac_render by exact Hfh.
  cbv beta iota.
  rewrite sign_of_exp by assumption.
  cbv beta iota.
  rewrite span_app; [|exact Hed|].
  2: { destruct Hs as [<-|[<-|[<-|[<-|[<-|[]]]]]]; simpl; try exact I; reflexivity. }
  cbv beta iota. unfold hex_value.
  destruct ed as [|e0 ed']; [now elim He|].
  destruct (hm ++ hf) as [|h0 hr] eqn:E.
  { apply app_eq_nil in E. destruct E as [E _]. now elim Hm. }
  cbv beta iota.
  destruct (digits_val 10 dec_val 0 (e0 :: ed')) as [e|]; [|reflexivity].
  destruct (digits_val 16 hex_val 0 (h0 :: hr)) as [d|]; [|reflexivity].
  destruct Hs as [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
Qed.

Lemma parse_fixed_prefix : forall (neg : bool) (r : list ascii),
  parse_fixed ((if neg then ["-"] else []) ++ "0" :: "x" :: r)
  = parse_hex (sgn neg) r.
Proof. intros [|] r; reflexivity. Qed.

(* The fixed parser reads every well-formed hexadecimal constant with its
   C99 value. *)
Theorem parse_fixed_hex_spec : forall (neg : bool) (hm hf : list ascii) (eneg : bool) (ed sfx : list ascii),
  hm <> [] -> forallb is_hex hm = true -> forallb is_hex hf = true ->
  ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
  parse_fixed (render_hex neg hm hf eneg ed sfx)
  = hex_value (sgn neg) hm hf eneg ed.
Proof.
  intros. unfold render_hex. rewrite parse_fixed_prefix. apply parse_hex_spec; assumption.
Qed.

(* The #305 reproducer literal 0x1.8p1f. *)
Definition hex_lit : list ascii := render_hex false ["1"] ["8"] false ["1"] ["f"].

Lemma hex_lit_text : hex_lit = list_ascii_of_string "0x1.8p1f"%string.
Proof. reflexivity. Qed.

Lemma hex_lit_value : exists q, hex_value 1 ["1"] ["8"] false ["1"] = Some q /\ (q == 3)%Q.
Proof. exists (24 # 8)%Q. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

Theorem parse_upstream_hex_lit : parse_upstream hex_lit = Some (0 # 1)%Q.
Proof. vm_compute. reflexivity. Qed.

Theorem parse_fixed_hex_lit : exists q, parse_fixed hex_lit = Some q /\ (q == 3)%Q.
Proof. exists (24 # 8)%Q. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

Close Scope char_scope.
