(* WbProofStatus: proof-status consolidation and proof-script loading in
   Frama-C 35.0~~dev WP.
   - WpPropId / Wpo / VCS: a property selected by several behaviors
     (`for A,B: assert P;`, `for A,B: loop invariant P;`) is reported
     Valid as soon as one of its goals is proved (wpPropId.ml:1127-1151,
     wpo.ml:636-697, cfgCalculus.ml:52-62, cfgWP.ml:1589-1625);
   - ProofSession / ProverScript: a malformed script file raises
     Json.Error, which escapes (ProofSession.ml:62-66, ProverScript.ml:541,647). *)

From Stdlib Require Import List Bool Arith Lia String Ascii.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Status of a property selected by several behaviors                    *)
(* ------------------------------------------------------------------ *)

(* A proof obligation: the property it belongs to, the behavior whose
   context it was generated in, and its prover verdict. *)
Record goal : Type := mkGoal { g_pid : nat; g_bhv : nat; g_valid : bool }.

(* Ground truth: does property pid hold in behavior b. *)
Definition oracle : Type := nat -> nat -> bool.

(* Provers are trusted: a valid goal entails its property in its behavior. *)
Definition goals_sound (holds : oracle) (gs : list goal) : Prop :=
  forall g, In g gs -> g_valid g = true -> holds (g_pid g) (g_bhv g) = true.

(* Upstream: the property is Valid once any of its goals is valid. *)
Definition status_upstream (pid : nat) (gs : list goal) : bool :=
  existsb (fun g => Nat.eqb (g_pid g) pid && g_valid g) gs.

Definition covered (pid b : nat) (gs : list goal) : bool :=
  existsb (fun g => Nat.eqb (g_pid g) pid && Nat.eqb (g_bhv g) b && g_valid g) gs.

(* Fix: every selected behavior needs its own valid goal, and the
   selected behavior list must be non-empty. *)
Definition status_fixed (pid : nat) (bhvs : list nat) (gs : list goal) : bool :=
  match bhvs with
  | [] => false
  | _ :: _ => forallb (fun b => covered pid b gs) bhvs
  end.

Theorem status_fixed_sound : forall holds gs pid bhvs,
  goals_sound holds gs -> status_fixed pid bhvs gs = true ->
  forall b, In b bhvs -> holds pid b = true.
Proof.
  intros holds gs pid [|b0 bhvs] Hs Hf b Hb; unfold status_fixed in Hf; [discriminate|].
  rewrite forallb_forall in Hf.
  specialize (Hf b Hb). unfold covered in Hf.
  apply existsb_exists in Hf. destruct Hf as [g [Hg E]].
  apply andb_prop in E. destruct E as [E Hv]. apply andb_prop in E. destruct E as [Ep Eb].
  apply Nat.eqb_eq in Ep. apply Nat.eqb_eq in Eb. subst.
  exact (Hs g Hg Hv).
Qed.

(* The fix is no stronger than needed: one valid goal per behavior. *)
Theorem status_fixed_complete : forall pid bhvs gs,
  bhvs <> [] ->
  (forall b, In b bhvs -> In (mkGoal pid b true) gs) -> status_fixed pid bhvs gs = true.
Proof.
  intros pid [|b0 bhvs] gs Hne H; [now elim Hne|].
  change (forallb (fun b => covered pid b gs) (b0 :: bhvs) = true).
  apply forallb_forall. intros b Hb.
  unfold covered. apply existsb_exists. exists (mkGoal pid b true). split; [auto|].
  simpl. rewrite !Nat.eqb_refl. reflexivity.
Qed.

(* On a single behavior, status_fixed implies status_upstream, and agrees
   with it whenever all goals for pid belong to that behavior. *)
Theorem status_fixed_single : forall pid b gs,
  status_fixed pid [b] gs = true -> status_upstream pid gs = true.
Proof.
  intros pid b gs H. unfold status_fixed in H. simpl in H. rewrite andb_true_r in H.
  unfold covered in H. unfold status_upstream. apply existsb_exists in H.
  destruct H as [g [Hg E]]. apply existsb_exists. exists g. split; [assumption|].
  apply andb_prop in E. destruct E as [E Hv]. apply andb_prop in E. destruct E as [Ep _].
  rewrite Ep, Hv. reflexivity.
Qed.

Theorem status_fixed_single_iff : forall pid b gs,
  (forall g, In g gs -> g_pid g = pid -> g_bhv g = b) ->
  status_fixed pid [b] gs = status_upstream pid gs.
Proof.
  intros pid b gs H. apply eq_true_iff_eq. split; [apply status_fixed_single|].
  intros Hu. unfold status_upstream in Hu. apply existsb_exists in Hu.
  destruct Hu as [g [Hg E]]. apply andb_prop in E. destruct E as [Ep Hv].
  unfold status_fixed. simpl. rewrite andb_true_r. unfold covered.
  apply existsb_exists. exists g. split; [exact Hg|].
  rewrite Ep, Hv. apply Nat.eqb_eq in Ep. rewrite (H g Hg Ep), Nat.eqb_refl. reflexivity.
Qed.

(* The #306 reproducer: `for A,B: assert P;` with P true under A only.
   Behavior A is 0, B is 1, the property is 0. *)
Definition bhv_holds : oracle := fun _ b => Nat.eqb b 0.
Definition bhv_goals : list goal := [mkGoal 0 0 true].
Definition bhv_selected : list nat := [0; 1].

Lemma bhv_goals_sound : goals_sound bhv_holds bhv_goals.
Proof. intros g [<-|[]] _. reflexivity. Qed.

Lemma bhv_upstream_valid : status_upstream 0 bhv_goals = true.
Proof. reflexivity. Qed.

Lemma bhv_fails_in_B : In 1 bhv_selected /\ bhv_holds 0 1 = false.
Proof. split; [right; left; reflexivity|reflexivity]. Qed.

Lemma bhv_fixed_unknown : status_fixed 0 bhv_selected bhv_goals = false.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Proof-script loading                                                  *)
(* ------------------------------------------------------------------ *)

Open Scope char_scope.

(* A nested inductive: no induction scheme is needed, none is generated. *)
Local Unset Elimination Schemes.

Inductive json : Type :=
| JNull
| JBool (b : bool)
| JNum (ds : list ascii)
| JStr (s : list ascii)
| JArr (l : list json)
| JObj (l : list (list ascii * json)).

Local Set Elimination Schemes.

Definition is_ws (c : ascii) : bool :=
  Ascii.eqb c " " || Ascii.eqb c (ascii_of_nat 10) || Ascii.eqb c (ascii_of_nat 13)
  || Ascii.eqb c (ascii_of_nat 9).

Definition is_digit (c : ascii) : bool :=
  let n := nat_of_ascii c in (Nat.leb 48 n && Nat.leb n 57)%bool.

Definition is_nonzero_digit (c : ascii) : bool :=
  let n := nat_of_ascii c in (Nat.leb 49 n && Nat.leb n 57)%bool.

Definition is_plain_str_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  (Nat.leb 32 n && negb (Ascii.eqb c """") && negb (Ascii.eqb c "\"))%bool.

Fixpoint skip_ws (l : list ascii) : list ascii :=
  match l with
  | c :: r => if is_ws c then skip_ws r else l
  | [] => []
  end.

Fixpoint span_digits (l : list ascii) : list ascii * list ascii :=
  match l with
  | c :: r => if is_digit c then let (a, b) := span_digits r in (c :: a, b) else ([], l)
  | [] => ([], [])
  end.

(* JSON string body up to the closing quote, supporting standard escapes. *)
Definition unescape_char (c : ascii) : option ascii :=
  match c with
  | """" => Some """"
  | "\" => Some "\"
  | "/" => Some "/"
  | "b" => Some (ascii_of_nat 8)
  | "f" => Some (ascii_of_nat 12)
  | "n" => Some (ascii_of_nat 10)
  | "r" => Some (ascii_of_nat 13)
  | "t" => Some (ascii_of_nat 9)
  | _ => None
  end.

Fixpoint pstr (l acc : list ascii) : option (list ascii * list ascii) :=
  match l with
  | [] => None
  | c :: r =>
      if Ascii.eqb c """" then Some (rev acc, r)
      else if Ascii.eqb c "\" then
        match r with
        | [] => None
        | e :: r' =>
            match unescape_char e with
            | Some u => pstr r' (u :: acc)
            | None => None
            end
        end
      else if Nat.ltb (nat_of_ascii c) 32 then None
      else pstr r (c :: acc)
  end.

(* RFC 8259 JSON number: optional '-', integer '0' or nonzero digits,
   optional fractional '.digits', optional exponent '[eE][+-]?digits'. *)
Definition pnum_exp (l : list ascii) : option (list ascii * list ascii) :=
  match l with
  | ec :: r =>
      if Ascii.eqb ec "e" || Ascii.eqb ec "E" then
        let (sg, r1) :=
          match r with
          | sc :: r' =>
              if Ascii.eqb sc "+" || Ascii.eqb sc "-" then ([sc], r') else ([], r)
          | [] => ([], [])
          end in
        let (ed, r2) := span_digits r1 in
        match ed with
        | [] => None
        | _ => Some (ec :: sg ++ ed, r2)
        end
      else Some ([], l)
  | [] => Some ([], [])
  end.

Definition pnum_frac (l : list ascii) : option (list ascii * list ascii) :=
  match l with
  | "." :: r =>
      let (fd, r1) := span_digits r in
      match fd with
      | [] => None
      | _ => Some ("." :: fd, r1)
      end
  | _ => Some ([], l)
  end.

Definition pnum_int (r0 : list ascii) : option (list ascii * list ascii) :=
  match r0 with
  | [] => None
  | c :: r1 =>
      if Ascii.eqb c "0" then Some (["0"], r1)
      else if is_nonzero_digit c then
        let (ds, r2) := span_digits r1 in Some (c :: ds, r2)
      else None
  end.

Definition pnum (l : list ascii) : option (list ascii * list ascii) :=
  let (sg, r0) :=
    match l with
    | c :: r => if Ascii.eqb c "-" then (["-"], r) else ([], l)
    | [] => ([], [])
    end in
  match pnum_int r0 with
  | None => None
  | Some (idigs, r1) =>
      match pnum_frac r1 with
      | None => None
      | Some (fdigs, r2) =>
          match pnum_exp r2 with
          | None => None
          | Some (edigs, r3) => Some (sg ++ idigs ++ fdigs ++ edigs, r3)
          end
      end
  end.

(* Json.load_file, on the JSON subset scripts use; the fuel bounds the
   nesting depth and element count and running out of it is a parse error. *)
Fixpoint pv (n : nat) (l : list ascii) {struct n} : option (json * list ascii) :=
  match n with
  | O => None
  | S m =>
      match skip_ws l with
      | "{" :: r =>
          match skip_ws r with
          | "}" :: r' => Some (JObj [], r')
          | _ => pmembers m r []
          end
      | "[" :: r =>
          match skip_ws r with
          | "]" :: r' => Some (JArr [], r')
          | _ => pelems m r []
          end
      | """" :: r =>
          match pstr r [] with
          | Some (s, r') => Some (JStr s, r')
          | None => None
          end
      | "t" :: "r" :: "u" :: "e" :: r => Some (JBool true, r)
      | "f" :: "a" :: "l" :: "s" :: "e" :: r => Some (JBool false, r)
      | "n" :: "u" :: "l" :: "l" :: r => Some (JNull, r)
      | "-" :: r =>
          match pnum ("-" :: r) with
          | Some (ds, r') => Some (JNum ds, r')
          | None => None
          end
      | c :: r =>
          if is_digit c then
            match pnum (c :: r) with
            | Some (ds, r') => Some (JNum ds, r')
            | None => None
            end
          else None
      | [] => None
      end
  end
with pmembers (n : nat) (l : list ascii) (acc : list (list ascii * json)) {struct n}
  : option (json * list ascii) :=
  match n with
  | O => None
  | S m =>
      match skip_ws l with
      | """" :: r =>
          match pstr r [] with
          | Some (k, r1) =>
              match skip_ws r1 with
              | ":" :: r2 =>
                  match pv m r2 with
                  | Some (v, r3) =>
                      match skip_ws r3 with
                      | "," :: r4 => pmembers m r4 ((k, v) :: acc)
                      | "}" :: r4 => Some (JObj (rev ((k, v) :: acc)), r4)
                      | _ => None
                      end
                  | None => None
                  end
              | _ => None
              end
          | None => None
          end
      | _ => None
      end
  end
with pelems (n : nat) (l : list ascii) (acc : list json) {struct n}
  : option (json * list ascii) :=
  match n with
  | O => None
  | S m =>
      match pv m l with
      | Some (v, r1) =>
          match skip_ws r1 with
          | "," :: r2 => pelems m r2 (v :: acc)
          | "]" :: r2 => Some (JArr (rev (v :: acc)), r2)
          | _ => None
          end
      | None => None
      end
  end.

Definition parse_json (txt : list ascii) : option json :=
  match pv (2 * List.length txt + 2) txt with
  | Some (j, r) => match skip_ws r with [] => Some j | _ => None end
  | None => None
  end.

(* ------------------------------------------------------------------ *)
(* Specification of parse_json: round-trip on rendered JSON              *)
(* ------------------------------------------------------------------ *)

Definition wf_jnum_digits (ds : list ascii) : bool :=
  match ds with
  | [] => false
  | c :: r =>
      if Ascii.eqb c "0" then match r with [] => true | _ => false end
      else is_nonzero_digit c && forallb is_digit r
  end.

Definition wf_jnum (ds : list ascii) : bool :=
  match ds with
  | [] => false
  | c :: r => if Ascii.eqb c "-" then wf_jnum_digits r else wf_jnum_digits ds
  end.

Fixpoint wf_json (j : json) : bool :=
  match j with
  | JNull | JBool _ => true
  | JNum ds => wf_jnum ds
  | JStr s => forallb is_plain_str_char s
  | JArr l => forallb wf_json l
  | JObj l =>
      forallb (fun kv => forallb is_plain_str_char (fst kv) && wf_json (snd kv)) l
  end.

Fixpoint render_json (j : json) : list ascii :=
  match j with
  | JNull => list_ascii_of_string "null"%string
  | JBool true => list_ascii_of_string "true"%string
  | JBool false => list_ascii_of_string "false"%string
  | JNum ds => ds
  | JStr s => """" :: s ++ [""""]
  | JArr [] => ["["; "]"]
  | JArr (x :: xs) =>
      "[" :: render_json x ++
      flat_map (fun y => "," :: render_json y) xs ++ ["]"]
  | JObj [] => ["{"; "}"]
  | JObj ((k, v) :: kvs) =>
      "{" :: """" :: k ++ """" :: ":" :: render_json v ++
      flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) kvs ++
      ["}"]
  end.

Definition is_jdelim (r : list ascii) : Prop :=
  match r with
  | [] => True
  | "," :: _ | "]" :: _ | "}" :: _ => True
  | _ => False
  end.

Lemma skip_ws_nonws : forall c l, is_ws c = false -> skip_ws (c :: l) = c :: l.
Proof. intros c l H. simpl. rewrite H. reflexivity. Qed.

Lemma pstr_plain : forall s acc rest,
  forallb is_plain_str_char s = true ->
  pstr (s ++ """" :: rest) acc = Some (rev acc ++ s, rest).
Proof.
  induction s as [|c s IH]; intros acc rest Hs; simpl in *.
  - rewrite app_nil_r. reflexivity.
  - apply andb_prop in Hs. destruct Hs as [Hc Hs].
    unfold is_plain_str_char in Hc. apply andb_prop in Hc. destruct Hc as [Hc Hbs].
    apply andb_prop in Hc. destruct Hc as [Hge Hq].
    apply negb_true_iff in Hq. apply negb_true_iff in Hbs.
    rewrite Hq, Hbs.
    assert (Hlt : Nat.ltb (nat_of_ascii c) 32 = false) by (apply Nat.leb_le in Hge; apply Nat.ltb_ge; lia).
    rewrite Hlt. rewrite IH by exact Hs.
    simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma span_digits_app : forall l r,
  forallb is_digit l = true -> is_jdelim r ->
  span_digits (l ++ r) = (l, r).
Proof.
  induction l as [|c l IH]; intros r Hl Hr; simpl in *.
  - destruct r as [|d r]; [reflexivity|].
    destruct d as [[] [] [] [] [] [] [] []]; simpl in Hr; try contradiction; reflexivity.
  - apply andb_prop in Hl. destruct Hl as [Hc Hl]. rewrite Hc, IH by assumption. reflexivity.
Qed.

Lemma pnum_delim : forall r, is_jdelim r -> pnum_frac r = Some ([], r) /\ pnum_exp r = Some ([], r).
Proof.
  intros [|c r] Hr; [split; reflexivity|].
  destruct c as [[] [] [] [] [] [] [] []]; simpl in Hr; try contradiction; split; reflexivity.
Qed.

Lemma pnum_int_wf : forall d r,
  wf_jnum_digits d = true -> is_jdelim r -> pnum_int (d ++ r) = Some (d, r).
Proof.
  intros [|c d] r Hd Hr; [discriminate|].
  unfold wf_jnum_digits in Hd. simpl.
  destruct (Ascii.eqb c "0") eqn:Ez.
  - apply Ascii.eqb_eq in Ez. subst c. destruct d; [reflexivity|discriminate].
  - apply andb_prop in Hd. destruct Hd as [Hnz Hd].
    rewrite Hnz, (span_digits_app d r Hd Hr). reflexivity.
Qed.

Lemma pnum_wf : forall ds r,
  wf_jnum ds = true -> is_jdelim r -> pnum (ds ++ r) = Some (ds, r).
Proof.
  intros [|c ds] r Hw Hr; [discriminate|].
  destruct (pnum_delim r Hr) as [Hfr Hex].
  unfold wf_jnum in Hw. unfold pnum. simpl.
  destruct (Ascii.eqb c "-") eqn:Em.
  - apply Ascii.eqb_eq in Em. subst c.
    rewrite pnum_int_wf by assumption. rewrite Hfr, Hex, !app_nil_r. reflexivity.
  - change (c :: ds ++ r) with ((c :: ds) ++ r).
    rewrite pnum_int_wf by assumption. rewrite Hfr, Hex, !app_nil_r. reflexivity.
Qed.

Lemma render_json_nonempty : forall j, wf_json j = true -> 1 <= List.length (render_json j).
Proof.
  intros j Hw. destruct j; simpl in *; try lia.
  - destruct b; simpl; lia.
  - destruct ds; [discriminate|simpl; lia].
  - destruct l; simpl; lia.
  - destruct l as [|[k v] kvs]; simpl; lia.
Qed.

Lemma render_json_head_safe : forall j r,
  wf_json j = true ->
  exists c t, skip_ws (render_json j ++ r) = c :: t /\ is_ws c = false /\ c <> "]".
Proof.
  intros j r Hw. destruct j; simpl in *.
  - exists "n", ("u" :: "l" :: "l" :: r). repeat split; first [reflexivity | discriminate].
  - destruct b.
    + exists "t", ("r" :: "u" :: "e" :: r). repeat split; first [reflexivity | discriminate].
    + exists "f", ("a" :: "l" :: "s" :: "e" :: r). repeat split; first [reflexivity | discriminate].
  - destruct ds as [|c ds]; [discriminate|].
    unfold wf_jnum in Hw.
    assert (Hws : is_ws c = false /\ c <> "]").
    { destruct (Ascii.eqb c "-") eqn:Em.
      - apply Ascii.eqb_eq in Em. subst c. split; [reflexivity|discriminate].
      - destruct (Ascii.eqb c "0") eqn:Ez.
        + apply Ascii.eqb_eq in Ez. subst c. split; [reflexivity|discriminate].
        + unfold wf_jnum_digits in Hw. rewrite Ez in Hw.
          apply andb_prop in Hw. destruct Hw as [Hnz _].
          unfold is_nonzero_digit in Hnz. apply andb_prop in Hnz. destruct Hnz as [H1 H2].
          apply Nat.leb_le in H1. apply Nat.leb_le in H2.
          split.
          * unfold is_ws.
            repeat match goal with
            | |- context [Ascii.eqb c ?x] =>
                destruct (Ascii.eqb_spec c x) as [->|?]; [cbv in H1, H2; lia|]
            end; reflexivity.
          * intro E. subst c. cbv in H1, H2. lia. }
    destruct Hws as [Hws Hne].
    exists c, (ds ++ r). simpl. rewrite Hws. repeat split; assumption.
  - exists """", ((s ++ [""""]) ++ r). repeat split; first [reflexivity | discriminate].
  - destruct l.
    + exists "[", ("]" :: r). repeat split; first [reflexivity | discriminate].
    + exists "[", ((render_json j ++ flat_map (fun y => "," :: render_json y) l ++ ["]"]) ++ r).
      repeat split; first [reflexivity | discriminate].
  - destruct l as [|[k v] kvs].
    + exists "{", ("}" :: r). repeat split; first [reflexivity | discriminate].
    + exists "{", (("""" :: k ++ """" :: ":" :: render_json v ++
                    flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) kvs ++
                    ["}"]) ++ r).
      repeat split; first [reflexivity | discriminate].
Qed.

Lemma wf_jnum_head : forall c ds,
  wf_jnum (c :: ds) = true ->
  is_ws c = false /\ (c = "-" \/ is_digit c = true).
Proof.
  intros c ds Hw. unfold wf_jnum in Hw.
  destruct (Ascii.eqb c "-") eqn:Em.
  - apply Ascii.eqb_eq in Em. subst c. split; [reflexivity|left; reflexivity].
  - destruct (Ascii.eqb c "0") eqn:Ez.
    + apply Ascii.eqb_eq in Ez. subst c. split; [reflexivity|right; reflexivity].
    + unfold wf_jnum_digits in Hw. rewrite Ez in Hw.
      apply andb_prop in Hw. destruct Hw as [Hnz _].
      unfold is_nonzero_digit in Hnz. apply andb_prop in Hnz. destruct Hnz as [H1 H2].
      apply Nat.leb_le in H1. apply Nat.leb_le in H2.
      split.
      * unfold is_ws.
        repeat match goal with
        | |- context [Ascii.eqb c ?x] =>
            destruct (Ascii.eqb_spec c x) as [->|?]; [cbv in H1, H2; lia|]
        end; reflexivity.
      * right. unfold is_digit. apply andb_true_intro; split; apply Nat.leb_le; lia.
Qed.

Lemma pv_render_strong : forall bound j,
  List.length (render_json j) <= bound ->
  wf_json j = true ->
  forall fuel r, 2 * List.length (render_json j) <= fuel -> is_jdelim r ->
  pv (S fuel) (render_json j ++ r) = Some (j, r).
Proof.
  induction bound as [|bound IH]; intros j Hlen Hw fuel r Hfuel Hr.
  - pose proof (render_json_nonempty j Hw). lia.
  - destruct j as [|b|ds|s|l|l].
    + reflexivity.
    + destruct b; reflexivity.
    + pose proof (pnum_wf ds r Hw Hr) as Hpn.
      destruct ds as [|c ds']; [discriminate|].
      destruct (wf_jnum_head c ds' Hw) as [Hws [->|Hdig]].
      * simpl in Hpn |- *. rewrite Hpn. reflexivity.
      * simpl in Hpn |- *. rewrite Hws.
        destruct (Ascii.eqb c "{") eqn:E1; [apply Ascii.eqb_eq in E1; subst; discriminate|].
        destruct (Ascii.eqb c "[") eqn:E2; [apply Ascii.eqb_eq in E2; subst; discriminate|].
        destruct (Ascii.eqb c """") eqn:E3; [apply Ascii.eqb_eq in E3; subst; discriminate|].
        destruct (Ascii.eqb c "t") eqn:E4; [apply Ascii.eqb_eq in E4; subst; discriminate|].
        destruct (Ascii.eqb c "f") eqn:E5; [apply Ascii.eqb_eq in E5; subst; discriminate|].
        destruct (Ascii.eqb c "n") eqn:E6; [apply Ascii.eqb_eq in E6; subst; discriminate|].
        destruct (Ascii.eqb c "-") eqn:E7; [apply Ascii.eqb_eq in E7; subst; discriminate|].
        assert (Hgoal : match c :: ds' ++ r with
                        | "{" :: r0 => match skip_ws r0 with "}" :: r' => Some (JObj [], r') | _ => pmembers fuel r0 [] end
                        | "[" :: r0 => match skip_ws r0 with "]" :: r' => Some (JArr [], r') | _ => pelems fuel r0 [] end
                        | """" :: r0 => match pstr r0 [] with Some (s, r') => Some (JStr s, r') | None => None end
                        | "t" :: "r" :: "u" :: "e" :: r0 => Some (JBool true, r0)
                        | "f" :: "a" :: "l" :: "s" :: "e" :: r0 => Some (JBool false, r0)
                        | "n" :: "u" :: "l" :: "l" :: r0 => Some (JNull, r0)
                        | "-" :: r0 => match pnum ("-" :: r0) with Some (ds0, r') => Some (JNum ds0, r') | None => None end
                        | c0 :: r0 => if is_digit c0 then match pnum (c0 :: r0) with Some (ds0, r') => Some (JNum ds0, r') | None => None end else None
                        | [] => None
                        end = Some (JNum (c :: ds'), r)).
        { destruct c as [[] [] [] [] [] [] [] []]; try (vm_compute in Hdig; discriminate);
            simpl; rewrite Hpn; reflexivity. }
        exact Hgoal.
    + simpl in *. rewrite <- app_assoc. simpl. rewrite pstr_plain by exact Hw. reflexivity.
    + destruct l as [|x xs]; [reflexivity|].
      simpl in Hw. apply andb_prop in Hw. destruct Hw as [Hx Hxs].
      cbn [render_json app]. rewrite <- !app_assoc. simpl pv.
      destruct (render_json_head_safe x (flat_map (fun y => "," :: render_json y) xs ++ "]" :: r) Hx)
        as [ch [tl [Hsk [_ Hne]]]].
      rewrite Hsk.
      assert (Hpe : match ch :: tl with
                    | "]" :: r' => Some (JArr [], r')
                    | _ => pelems fuel (render_json x ++ flat_map (fun y => "," :: render_json y) xs ++ "]" :: r) []
                    end =
                    pelems fuel (render_json x ++ flat_map (fun y => "," :: render_json y) xs ++ "]" :: r) []).
      { destruct (Ascii.eqb_spec ch "]") as [->|?]; [contradiction|].
        destruct ch as [[] [] [] [] [] [] [] []]; try reflexivity; exfalso; apply n; reflexivity. }
      rewrite Hpe. clear Hpe Hsk ch tl Hne.
      assert (Helems : forall ys acc f,
                forallb wf_json ys = true ->
                (forall y, In y ys -> List.length (render_json y) <= bound) ->
                2 * List.length (flat_map (fun y => "," :: render_json y) ys) + 1 <= f ->
                pelems f
                  (match ys with
                   | [] => "]" :: r
                   | y :: ys' => render_json y ++ flat_map (fun z => "," :: render_json z) ys' ++ "]" :: r
                   end) acc
                = match ys with
                  | [] => None
                  | _ => Some (JArr (rev acc ++ ys), r)
                  end).
      { induction ys as [|y ys' IHy]; intros acc f Hys Hbd Hf.
        - destruct f as [|f']; [lia|destruct f'; reflexivity].
        - destruct f as [|f']; [lia|].
          simpl in Hys. apply andb_prop in Hys. destruct Hys as [Hy Hys'].
          simpl pelems.
          assert (Hlen_y : List.length (render_json y) <= bound) by (apply Hbd; left; reflexivity).
          assert (Hlen_fm : List.length (flat_map (fun z => "," :: render_json z) (y :: ys'))
                            = S (List.length (render_json y)) +
                              List.length (flat_map (fun z => "," :: render_json z) ys'))
            by (simpl; rewrite length_app; lia).
          assert (Hf_y : exists f0, f' = S f0 /\ 2 * List.length (render_json y) <= f0).
          { pose proof (render_json_nonempty y Hy). destruct f' as [|f0]; [lia|exists f0; lia]. }
          destruct Hf_y as [f0 [Ef' Hf0]]. subst f'.
          destruct ys' as [|y2 ys''].
          + rewrite IH with (j := y); [|exact Hlen_y|exact Hy|exact Hf0|exact I].
            simpl. reflexivity.
          + cbn [flat_map app]. rewrite <- !app_assoc.
            rewrite IH with (j := y); [|exact Hlen_y|exact Hy|exact Hf0|exact I].
            replace (skip_ws ("," :: render_json y2 ++ flat_map (fun z => "," :: render_json z) ys'' ++ "]" :: r))
              with ("," :: render_json y2 ++ flat_map (fun z => "," :: render_json z) ys'' ++ "]" :: r) by reflexivity.
            assert (Hf_next : 2 * List.length (flat_map (fun z => "," :: render_json z) (y2 :: ys'')) + 1 <= S f0).
            { pose proof (render_json_nonempty y Hy). lia. }
            specialize (IHy (y :: acc) (S f0) Hys'
                          (fun z Hz => Hbd z (or_intror Hz)) Hf_next).
            rewrite IHy. simpl. rewrite <- app_assoc. reflexivity. }
      assert (Hlen_all : List.length (render_json (JArr (x :: xs)))
                         = 2 + List.length (render_json x) +
                           List.length (flat_map (fun y => "," :: render_json y) xs)).
      { simpl. rewrite !length_app. simpl. lia. }
      assert (Hbd_all : forall y, In y (x :: xs) -> List.length (render_json y) <= bound).
      { intros y [<-|Hin]; [lia|].
        assert (Hle_fm : List.length (render_json y) <= List.length (flat_map (fun z => "," :: render_json z) xs)).
        { clear - Hin. induction xs as [|z zs IHz]; [contradiction|].
          simpl. rewrite length_app. destruct Hin as [<-|Hin]; [simpl; lia|specialize (IHz Hin); lia]. }
        lia. }
      assert (Hf_arr : 2 * List.length (flat_map (fun y => "," :: render_json y) (x :: xs)) + 1 <= fuel).
      { simpl in *. rewrite length_app in *. lia. }
      specialize (Helems (x :: xs) [] fuel ltac:(simpl; rewrite Hx, Hxs; reflexivity) Hbd_all Hf_arr).
      exact Helems.
    + destruct l as [|[k0 v0] kvs]; [reflexivity|].
      simpl in Hw. apply andb_prop in Hw. destruct Hw as [Hkv0 Hkvs].
      apply andb_prop in Hkv0. destruct Hkv0 as [Hk0 Hv0].
      cbn [render_json app]. rewrite <- !app_assoc. simpl pv.
      assert (Hmems : forall ms acc f,
                forallb (fun kv => forallb is_plain_str_char (fst kv) && wf_json (snd kv)) ms = true ->
                (forall kv, In kv ms -> List.length (render_json (snd kv)) <= bound) ->
                2 * List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) ms) + 1 <= f ->
                pmembers f
                  (match ms with
                   | [] => "}" :: r
                   | (k, v) :: ms' =>
                       """" :: k ++ """" :: ":" :: render_json v ++
                       flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) ms' ++
                       "}" :: r
                   end) acc
                = match ms with
                  | [] => None
                  | _ => Some (JObj (rev acc ++ ms), r)
                  end).
      { induction ms as [|[k v] ms' IHm]; intros acc f Hms Hbd Hf.
        - destruct f as [|f']; [lia|reflexivity].
        - destruct f as [|f']; [lia|].
          simpl in Hms. apply andb_prop in Hms. destruct Hms as [Hkv Hms'].
          apply andb_prop in Hkv. destruct Hkv as [Hk Hv].
          simpl pmembers.
          assert (Hlen_v : List.length (render_json v) <= bound)
            by (exact (Hbd (k, v) (or_introl eq_refl))).
          assert (Hlen_fm : List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) ((k, v) :: ms'))
                            = 4 + List.length k + List.length (render_json v) +
                              List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) ms'))
            by (simpl; rewrite !length_app; simpl; lia).
          assert (Hf_v : exists f0, f' = S f0 /\ 2 * List.length (render_json v) <= f0).
          { pose proof (render_json_nonempty v Hv). destruct f' as [|f0]; [lia|exists f0; lia]. }
          destruct Hf_v as [f0 [Ef' Hf0]]. subst f'.
          rewrite pstr_plain by exact Hk. cbn [rev app].
          rewrite skip_ws_nonws by reflexivity.
          destruct ms' as [|[k2 v2] ms''].
          + cbn [flat_map app].
            rewrite IH with (j := v); [|exact Hlen_v|exact Hv|exact Hf0|exact I].
            rewrite skip_ws_nonws by reflexivity. simpl. reflexivity.
          + cbn [flat_map app fst snd]. rewrite <- !app_assoc.
            rewrite IH with (j := v); [|exact Hlen_v|exact Hv|exact Hf0|exact I].
            rewrite skip_ws_nonws by reflexivity. cbv iota.
            assert (Hf_next : 2 * List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) ((k2, v2) :: ms'')) + 1 <= S f0).
            { pose proof (render_json_nonempty v Hv). lia. }
            specialize (IHm ((k, v) :: acc) (S f0) Hms'
                          (fun kv Hkv => Hbd kv (or_intror Hkv)) Hf_next).
            cbn [app]. rewrite IHm. simpl. rewrite <- app_assoc. reflexivity. }
      assert (Hlen_all : List.length (render_json (JObj ((k0, v0) :: kvs)))
                         = 5 + List.length k0 + List.length (render_json v0) +
                           List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) kvs)).
      { simpl. rewrite !length_app. simpl. rewrite !length_app. simpl. lia. }
      assert (Hbd_all : forall kv, In kv ((k0, v0) :: kvs) -> List.length (render_json (snd kv)) <= bound).
      { intros [k v] [E|Hin].
        - injection E; intros -> ->. simpl. lia.
        - assert (Hle_fm : List.length (render_json v) <=
                           List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) kvs)).
          { clear - Hin. induction kvs as [|[ka va] ks IHk]; [contradiction|].
            simpl. rewrite !length_app. simpl. repeat rewrite length_app. destruct Hin as [E|Hin].
            - injection E; intros -> ->. simpl. lia.
            - specialize (IHk Hin). simpl. lia. }
          simpl. lia. }
      assert (Hf_obj : 2 * List.length (flat_map (fun kv => "," :: """" :: fst kv ++ """" :: ":" :: render_json (snd kv)) ((k0, v0) :: kvs)) + 1 <= fuel).
      { simpl in *. repeat rewrite length_app in *. simpl in *. repeat rewrite length_app in *. simpl in *. lia. }
      specialize (Hmems ((k0, v0) :: kvs) [] fuel ltac:(simpl; rewrite Hk0, Hv0, Hkvs; reflexivity) Hbd_all Hf_obj).
      simpl in Hmems. rewrite <- !app_assoc. cbn [app]. exact Hmems.
Qed.

Theorem parse_json_roundtrip : forall j,
  wf_json j = true -> parse_json (render_json j) = Some j.
Proof.
  intros j Hw. unfold parse_json.
  replace (2 * List.length (render_json j) + 2)
    with (S (2 * List.length (render_json j) + 1)) by lia.
  rewrite <- (app_nil_r (render_json j)) at 2.
  rewrite (pv_render_strong (List.length (render_json j)) j ltac:(lia) Hw
             (2 * List.length (render_json j) + 1) [] ltac:(lia) I).
  reflexivity.
Qed.

(* Negative checks: malformed JSON inputs are rejected. *)
Theorem parse_json_rejects_malformed :
  parse_json (list_ascii_of_string "{ garbage"%string) = None /\
  parse_json (list_ascii_of_string "01"%string) = None /\
  parse_json (list_ascii_of_string """unterminated"%string) = None /\
  parse_json (list_ascii_of_string "[1,]"%string) = None /\
  parse_json (list_ascii_of_string "1 2"%string) = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Real WP session script features: floats, negative numbers, escapes. *)
Theorem parse_json_wp_features :
  parse_json (list_ascii_of_string "{""time"": 0.01, ""delta"": -1e-3, ""msg"": ""a\""b\\c\n""}"%string) <> None.
Proof. vm_compute. discriminate. Qed.

(* ProofScript.decode: a script is a list of alternatives; any other
   JSON value is a script error, reported and then ignored. *)
Definition decode (j : json) : option (list json) :=
  match j with JArr l => Some l | _ => None end.

Inductive outcome : Type :=
| OCrash                      (* exception escapes: the run aborts *)
| OScript (s : list json)     (* the script is replayed *)
| OFallback.                  (* script error or no script: default provers *)

Definition script_of (j : json) : outcome :=
  match decode j with Some s => OScript s | None => OFallback end.

(* Upstream: Json.Error from a malformed file is not caught. *)
Definition load_upstream (file : option (list ascii)) : outcome :=
  match file with
  | None => OFallback
  | Some txt => match parse_json txt with Some j => script_of j | None => OCrash end
  end.

(* Fix: a parse error is a script error like any other. *)
Definition load_fixed (file : option (list ascii)) : outcome :=
  match file with
  | None => OFallback
  | Some txt => match parse_json txt with Some j => script_of j | None => OFallback end
  end.

Theorem load_fixed_total : forall file, load_fixed file <> OCrash.
Proof.
  intros [txt|]; simpl; [|discriminate].
  destruct (parse_json txt) as [j|]; [|discriminate].
  unfold script_of. destruct (decode j); discriminate.
Qed.

Theorem load_fixed_agrees : forall txt,
  parse_json txt <> None -> load_fixed (Some txt) = load_upstream (Some txt).
Proof.
  intros txt H. simpl. destruct (parse_json txt); [reflexivity|]. now elim H.
Qed.

Theorem load_fixed_agrees_total : forall file,
  load_upstream file <> OCrash -> load_fixed file = load_upstream file.
Proof.
  intros [txt|] H; [|reflexivity]. simpl in *.
  destruct (parse_json txt); [reflexivity|]. now elim H.
Qed.

(* The #307 reproducer script file and its control. *)
Definition script_bad : list ascii := list_ascii_of_string "{ garbage"%string.
Definition script_ctl : list ascii := list_ascii_of_string "{}"%string.

Lemma script_bad_crashes : load_upstream (Some script_bad) = OCrash.
Proof. reflexivity. Qed.

Lemma script_ctl_falls_back : load_upstream (Some script_ctl) = OFallback.
Proof. reflexivity. Qed.

Lemma script_bad_fixed : load_fixed (Some script_bad) = OFallback.
Proof. reflexivity. Qed.

Lemma script_array_parses :
  parse_json (list_ascii_of_string "[ {""prover"": ""alt-ergo""} , true ]"%string)
  = Some (JArr [JObj [(list_ascii_of_string "prover"%string,
                       JStr (list_ascii_of_string "alt-ergo"%string))]; JBool true]).
Proof. reflexivity. Qed.

Close Scope char_scope.
