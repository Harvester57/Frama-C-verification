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

(* Fix: every selected behavior needs its own valid goal. *)
Definition status_fixed (pid : nat) (bhvs : list nat) (gs : list goal) : bool :=
  forallb (fun b => covered pid b gs) bhvs.

Theorem status_fixed_sound : forall holds gs pid bhvs,
  goals_sound holds gs -> status_fixed pid bhvs gs = true ->
  forall b, In b bhvs -> holds pid b = true.
Proof.
  intros holds gs pid bhvs Hs Hf b Hb. unfold status_fixed in Hf.
  rewrite forallb_forall in Hf. specialize (Hf b Hb). unfold covered in Hf.
  apply existsb_exists in Hf. destruct Hf as [g [Hg E]].
  apply andb_prop in E. destruct E as [E Hv]. apply andb_prop in E. destruct E as [Ep Eb].
  apply Nat.eqb_eq in Ep. apply Nat.eqb_eq in Eb. subst.
  exact (Hs g Hg Hv).
Qed.

(* The fix is no stronger than needed: one valid goal per behavior. *)
Theorem status_fixed_complete : forall pid bhvs gs,
  (forall b, In b bhvs -> In (mkGoal pid b true) gs) -> status_fixed pid bhvs gs = true.
Proof.
  intros pid bhvs gs H. unfold status_fixed. apply forallb_forall. intros b Hb.
  unfold covered. apply existsb_exists. exists (mkGoal pid b true). split; [auto|].
  simpl. rewrite !Nat.eqb_refl. reflexivity.
Qed.

(* On a single behavior the fix agrees with upstream. *)
Theorem status_fixed_single : forall pid b gs,
  status_fixed pid [b] gs = true -> status_upstream pid gs = true.
Proof.
  intros pid b gs H. unfold status_fixed in H. simpl in H. rewrite andb_true_r in H.
  unfold covered in H. unfold status_upstream. apply existsb_exists in H.
  destruct H as [g [Hg E]]. apply existsb_exists. exists g. split; [assumption|].
  apply andb_prop in E. destruct E as [E Hv]. apply andb_prop in E. destruct E as [Ep _].
  rewrite Ep, Hv. reflexivity.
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

(* A string body up to the closing quote (no escapes). *)
Fixpoint pstr (l acc : list ascii) : option (list ascii * list ascii) :=
  match l with
  | [] => None
  | c :: r => if Ascii.eqb c """" then Some (rev acc, r) else pstr r (c :: acc)
  end.

(* Json.load_file, on the JSON subset scripts use; the fuel bounds the
   nesting depth and running out of it is a parse error. *)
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
      | c :: r =>
          if is_digit c then let (ds, r') := span_digits (c :: r) in Some (JNum ds, r')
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
                      | "," :: r4 => pmembers m r4 (acc ++ [(k, v)])
                      | "}" :: r4 => Some (JObj (acc ++ [(k, v)]), r4)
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
          | "," :: r2 => pelems m r2 (acc ++ [v])
          | "]" :: r2 => Some (JArr (acc ++ [v]), r2)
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
