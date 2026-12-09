From Stdlib Require Import ZArith Bool List Lia.
From KernelStdlibAuxVerified Require Import KsaBase.
Import ListNotations.

Open Scope Z_scope.

(** * KsaPrintingCore: Core AST Printing Verification (Stage 47, Part 1)

    Covers KSA-PRINT-01 (GH #400), KSA-PRINT-02 (GH #402), and KSA-PRINT-03
    (GH #404) for src/kernel/services/ast_printing/ (cil_printer.ml, printer.ml).
    Re-exported by KsaPrinting.v.
*)

(** ========================================================================= *)
(** * Section 1: Dangling-Else Brace Insertion (KSA-PRINT-01, GH #400)        *)
(** ========================================================================= *)

Inductive c_stmt : Type :=
| CSAssign (v : Z)
| CSBreak
| CSGoto (lbl : Z)
| CSBlock (body : c_block)
| CSIf (cond : Z) (t e : c_block)
| CSIfGhostElse (cond : Z) (t ge : c_block)
| CSLoop (is_for : bool) (cond : Z) (body : c_block)
with c_block : Type :=
| CBNil
| CBCons (s : c_stmt) (rest : c_block).

Fixpoint wf_c_stmt (s : c_stmt) : Prop :=
  match s with
  | CSAssign _ | CSBreak | CSGoto _ => True
  | CSBlock blk => wf_c_block blk
  | CSIf _ t e => wf_c_block t /\ wf_c_block e
  | CSIfGhostElse _ t ge => ge <> CBNil /\ wf_c_block t /\ wf_c_block ge
  | CSLoop _ _ body => wf_c_block body
  end
with wf_c_block (blk : c_block) : Prop :=
  match blk with
  | CBNil => True
  | CBCons s rest => wf_c_stmt s /\ wf_c_block rest
  end.

(** Faithful upstream model of cil_printer.ml:1356-1365: omits Loop descent. *)
Fixpoint block_has_dangling_else_upstream (blk : c_block) : bool :=
  match blk with
  | CBCons s CBNil => stmt_has_dangling_else_upstream s
  | _ => false
  end
with stmt_has_dangling_else_upstream (s : c_stmt) : bool :=
  match s with
  | CSIfGhostElse _ _ _ => true
  | CSIf _ CBNil _ => true
  | CSIf _ (CBCons (CSGoto _) CBNil) _ => true
  | CSIf _ _ CBNil => true
  | CSIf _ _ (CBCons (CSGoto _) CBNil) => true
  | CSIf _ _ e => block_has_dangling_else_upstream e
  | CSBlock blk => block_has_dangling_else_upstream blk
  | CSLoop _ _ _ => false
  | _ => false
  end.

(** Verified fix: descends through CSLoop (while/for) as well as Block and If. *)
Fixpoint block_has_dangling_else (blk : c_block) : bool :=
  match blk with
  | CBCons s CBNil => stmt_has_dangling_else s
  | _ => false
  end
with stmt_has_dangling_else (s : c_stmt) : bool :=
  match s with
  | CSIfGhostElse _ _ _ => true
  | CSIf _ CBNil _ => true
  | CSIf _ (CBCons (CSGoto _) CBNil) _ => true
  | CSIf _ _ CBNil => true
  | CSIf _ _ (CBCons (CSGoto _) CBNil) => true
  | CSIf _ _ e => block_has_dangling_else e
  | CSBlock blk => block_has_dangling_else blk
  | CSLoop _ _ body => block_has_dangling_else body
  | _ => false
  end.

Inductive c_tok : Type :=
| CTAssign (v : Z)
| CTBreak
| CTGoto (lbl : Z)
| CTLBrace
| CTRBrace
| CTIf (cond : Z)
| CTElse
| CTGhostElse
| CTLoop (is_for : bool) (cond : Z).

Definition tok_is_else (ts : list c_tok) : bool :=
  match ts with CTElse :: _ | CTGhostElse :: _ => true | _ => false end.

Definition tok_is_rbrace (ts : list c_tok) : bool :=
  match ts with CTRBrace :: _ => true | _ => false end.

Fixpoint print_c_stmt_with (de_fn : c_block -> bool) (s : c_stmt) {struct s} : list c_tok :=
  match s with
  | CSAssign v => [CTAssign v]
  | CSBreak => [CTBreak]
  | CSGoto l => [CTGoto l]
  | CSBlock blk => CTLBrace :: print_c_stmts_with de_fn blk ++ [CTRBrace]
  | CSIf c t CBNil => CTIf c :: print_c_branch_with de_fn false t
  | CSIf c t e =>
      CTIf c :: print_c_branch_with de_fn true t
        ++ [CTElse] ++ print_c_branch_with de_fn false e
  | CSIfGhostElse c t ge =>
      CTIf c :: print_c_branch_with de_fn true t
        ++ [CTGhostElse] ++ print_c_branch_with de_fn false ge
  | CSLoop is_for c body =>
      CTLoop is_for c :: print_c_branch_with de_fn false body
  end
with print_c_stmts_with (de_fn : c_block -> bool) (blk : c_block) {struct blk} : list c_tok :=
  match blk with
  | CBNil => []
  | CBCons s rest => print_c_stmt_with de_fn s ++ print_c_stmts_with de_fn rest
  end
with print_c_branch_with (de_fn : c_block -> bool) (in_then : bool)
  (blk : c_block) {struct blk} : list c_tok :=
  match blk with
  | CBNil => [CTLBrace; CTRBrace]
  | CBCons s1 rest =>
      match rest with
      | CBNil =>
          match s1 with
          | CSBlock b =>
              CTLBrace :: CTLBrace :: print_c_stmts_with de_fn b ++ [CTRBrace; CTRBrace]
          | _ =>
              if in_then then
                if de_fn (CBCons s1 CBNil) then CTLBrace :: print_c_stmt_with de_fn s1 ++ [CTRBrace]
                else print_c_stmt_with de_fn s1
              else print_c_stmt_with de_fn s1
          end
      | CBCons s2 sr =>
          CTLBrace :: print_c_stmt_with de_fn s1 ++ print_c_stmt_with de_fn s2
            ++ print_c_stmts_with de_fn sr ++ [CTRBrace]
      end
  end.

Definition print_c_stmt (s : c_stmt) : list c_tok :=
  print_c_stmt_with block_has_dangling_else s.

Definition print_c_stmt_upstream (s : c_stmt) : list c_tok :=
  print_c_stmt_with block_has_dangling_else_upstream s.

(** ISO C99 6.8.4.1 greedy-else deterministic parser. *)
Fixpoint parse_c_stmt_k (fuel : nat) (ts : list c_tok)
  : ksa_res (c_stmt * list c_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | CTAssign v :: rest => KOk (CSAssign v, rest)
      | CTBreak :: rest => KOk (CSBreak, rest)
      | CTGoto l :: rest => KOk (CSGoto l, rest)
      | CTLBrace :: rest =>
          match parse_c_stmts_k n rest with
          | KOk (blk, r1) => KOk (CSBlock blk, r1)
          | KErr e => KErr e
          end
      | CTLoop is_for c :: rest =>
          match parse_c_branch_k n rest with
          | KOk (body, r1) => KOk (CSLoop is_for c body, r1)
          | KErr e => KErr e
          end
      | CTIf c :: rest =>
          match parse_c_branch_k n rest with
          | KOk (t, CTElse :: r1) =>
              match parse_c_branch_k n r1 with
              | KOk (e, r2) => KOk (CSIf c t e, r2)
              | KErr err => KErr err
              end
          | KOk (t, CTGhostElse :: r1) =>
              match parse_c_branch_k n r1 with
              | KOk (ge, r2) => KOk (CSIfGhostElse c t ge, r2)
              | KErr err => KErr err
              end
          | KOk (t, r1) => KOk (CSIf c t CBNil, r1)
          | KErr err => KErr err
          end
      | _ => KErr KErrSyntax
      end
  end
with parse_c_branch_k (fuel : nat) (ts : list c_tok)
  : ksa_res (c_block * list c_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | CTLBrace :: rest => parse_c_stmts_k n rest
      | _ =>
          match parse_c_stmt_k n ts with
          | KOk (s, r1) => KOk (CBCons s CBNil, r1)
          | KErr err => KErr err
          end
      end
  end
with parse_c_stmts_k (fuel : nat) (ts : list c_tok)
  : ksa_res (c_block * list c_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | CTRBrace :: rest => KOk (CBNil, rest)
      | _ =>
          match parse_c_stmt_k n ts with
          | KOk (s, r1) =>
              match parse_c_stmts_k n r1 with
              | KOk (blk, r2) => KOk (CBCons s blk, r2)
              | KErr err => KErr err
              end
          | KErr err => KErr err
          end
      end
  end.

Definition parse_c_stmt (ts : list c_tok) : ksa_res c_stmt :=
  match parse_c_stmt_k (3 * length ts + 4)%nat ts with
  | KOk (s, []) => KOk s
  | KOk (_, _ :: _) => KErr KErrSyntax
  | KErr e => KErr e
  end.

Fixpoint c_stmt_fuel (s : c_stmt) : nat :=
  match s with
  | CSAssign _ | CSBreak | CSGoto _ => 1%nat
  | CSBlock blk => S (c_block_fuel blk)
  | CSIf _ t e => S (S (Nat.max (c_block_fuel t) (c_block_fuel e)))
  | CSIfGhostElse _ t ge => S (S (Nat.max (c_block_fuel t) (c_block_fuel ge)))
  | CSLoop _ _ body => S (S (c_block_fuel body))
  end
with c_block_fuel (blk : c_block) : nat :=
  match blk with
  | CBNil => 1%nat
  | CBCons s rest => S (Nat.max (c_stmt_fuel s) (c_block_fuel rest))
  end.

Lemma print_c_stmt_first_safe : forall de_fn s rest,
  tok_is_else (print_c_stmt_with de_fn s ++ rest) = false /\
  tok_is_rbrace (print_c_stmt_with de_fn s ++ rest) = false.
Proof.
  intros de_fn s rest. destruct s; simpl; split; try reflexivity; destruct e; reflexivity.
Qed.

Fixpoint c_stmt_roundtrip_aux (s : c_stmt) {struct s} :
  forall fuel rest,
    (c_stmt_fuel s <= fuel)%nat ->
    wf_c_stmt s ->
    (tok_is_else rest = true -> stmt_has_dangling_else s = false) ->
    parse_c_stmt_k fuel (print_c_stmt_with block_has_dangling_else s ++ rest) = KOk (s, rest)
with c_block_roundtrip_aux (blk : c_block) {struct blk} :
  (forall fuel rest,
    (c_block_fuel blk <= fuel)%nat ->
    wf_c_block blk ->
    parse_c_stmts_k fuel (print_c_stmts_with block_has_dangling_else blk ++ CTRBrace :: rest) =
      KOk (blk, rest)) /\
  (forall in_then fuel rest,
    (S (c_block_fuel blk) <= fuel)%nat ->
    wf_c_block blk ->
    (in_then = false -> tok_is_else rest = true -> block_has_dangling_else blk = false) ->
    parse_c_branch_k fuel (print_c_branch_with block_has_dangling_else in_then blk ++ rest) =
      KOk (blk, rest)).
Proof.
  - destruct s as [v | | l | blk | c t e | c t ge | is_for c body];
      intros fuel rest Hfuel Hwf Hde; destruct fuel as [| n]; simpl in Hfuel; try lia.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + simpl. rewrite <- app_assoc. simpl.
      rewrite (proj1 (c_block_roundtrip_aux blk) n rest); [reflexivity | lia | exact Hwf].
    + pose proof (c_block_roundtrip_aux e) as IH_e.
      destruct e as [| e0 er].
      * assert (Hne : tok_is_else rest = false).
        { destruct (tok_is_else rest) eqn:E; [| reflexivity].
          specialize (Hde eq_refl). simpl in Hde.
          destruct t as [| [| | | | | | ] [| t1 t2]]; discriminate. }
        destruct Hwf as [Hwft _]. simpl.
        rewrite (proj2 (c_block_roundtrip_aux t) false n rest);
          [| lia | exact Hwft | intros _ Hte; rewrite Hne in Hte; discriminate].
        destruct rest as [| tk r']; [reflexivity |].
        destruct tk; simpl in Hne; try discriminate; reflexivity.
      * destruct Hwf as [Hwft Hwfe]. cbn [parse_c_stmt_k print_c_stmt_with app].
        rewrite <- !app_assoc. cbn [app].
        set (r1 := CTElse :: print_c_branch_with block_has_dangling_else false (CBCons e0 er) ++ rest).
        rewrite (proj2 (c_block_roundtrip_aux t) true n r1); [| lia | exact Hwft | discriminate].
        unfold r1.
        assert (Hde_e : tok_is_else rest = true -> block_has_dangling_else (CBCons e0 er) = false).
        { intros Hte. specialize (Hde Hte). simpl in Hde.
          destruct t as [| [| | | | | | ] [| t1 t2]]; try discriminate;
          (destruct er as [| e1 er1]; [destruct e0; try discriminate; exact Hde | reflexivity]). }
        rewrite (proj2 IH_e false n rest);
          [reflexivity | lia | exact Hwfe | intros _; exact Hde_e].
    + destruct Hwf as [_ [Hwft Hwfge]].
      assert (Hne : tok_is_else rest = false).
      { destruct (tok_is_else rest) eqn:E; [| reflexivity].
        specialize (Hde eq_refl). simpl in Hde. discriminate. }
      cbn [parse_c_stmt_k print_c_stmt_with app]. rewrite <- !app_assoc. cbn [app].
      set (r1 := CTGhostElse :: print_c_branch_with block_has_dangling_else false ge ++ rest).
      rewrite (proj2 (c_block_roundtrip_aux t) true n r1); [| lia | exact Hwft | discriminate].
      unfold r1.
      rewrite (proj2 (c_block_roundtrip_aux ge) false n rest);
        [reflexivity | lia | exact Hwfge | intros _ Hte; rewrite Hne in Hte; discriminate].
    + simpl.
      rewrite (proj2 (c_block_roundtrip_aux body) false n rest);
        [reflexivity | lia | exact Hwf | intros _; exact Hde].
  - assert (Hstmts : forall fuel rest,
      (c_block_fuel blk <= fuel)%nat ->
      wf_c_block blk ->
      parse_c_stmts_k fuel (print_c_stmts_with block_has_dangling_else blk ++ CTRBrace :: rest) =
        KOk (blk, rest)).
    { destruct blk as [| s sr]; intros fuel rest Hfuel Hwf;
        destruct fuel as [| n]; simpl in Hfuel; try lia; [reflexivity |].
      simpl. rewrite <- app_assoc. destruct Hwf as [Hs Hsr].
      destruct (print_c_stmt_first_safe block_has_dangling_else s
        (print_c_stmts_with block_has_dangling_else sr ++ CTRBrace :: rest)) as [_ Hrb].
      assert (Hstep : parse_c_stmt_k n (print_c_stmt_with block_has_dangling_else s ++
        (print_c_stmts_with block_has_dangling_else sr ++ CTRBrace :: rest)) =
        KOk (s, print_c_stmts_with block_has_dangling_else sr ++ CTRBrace :: rest)).
      { apply c_stmt_roundtrip_aux; [lia | exact Hs |].
        intros He. destruct sr as [| s2 sr2]; simpl in He; [discriminate |].
        rewrite <- app_assoc in He.
        destruct (print_c_stmt_first_safe block_has_dangling_else s2
          (print_c_stmts_with block_has_dangling_else sr2 ++ CTRBrace :: rest)) as [H1 _].
        rewrite H1 in He. discriminate. }
      remember (print_c_stmt_with block_has_dangling_else s ++
                print_c_stmts_with block_has_dangling_else sr ++ CTRBrace :: rest) as ts eqn:Ets.
      destruct ts as [| tk tr].
      - simpl in Hstep. destruct n; discriminate.
      - destruct tk; simpl in Hrb; try discriminate;
        (rewrite Hstep, (proj1 (c_block_roundtrip_aux sr) n rest); [reflexivity | lia | exact Hsr]). }
    split; [exact Hstmts |].
    intros in_then fuel rest Hfuel Hwf Hde.
    destruct fuel as [| n]; [simpl in Hfuel; lia |].
    destruct blk as [| s1 [| s2 sr]]; simpl.
    + destruct n; [simpl in Hfuel; lia | reflexivity].
    + pose proof (c_stmt_roundtrip_aux s1) as IH_s1.
      destruct s1 as [v1 | | l1 | b1 | c1 t1 e1 | c1 t1 ge1 | f1 c1 b1].
      * destruct in_then; destruct n; [simpl in Hfuel; lia | reflexivity | simpl in Hfuel; lia | reflexivity].
      * destruct in_then; destruct n; [simpl in Hfuel; lia | reflexivity | simpl in Hfuel; lia | reflexivity].
      * destruct in_then; destruct n; [simpl in Hfuel; lia | reflexivity | simpl in Hfuel; lia | reflexivity].
      * simpl; rewrite <- app_assoc; simpl;
        destruct n as [| [| n2]]; [simpl in Hfuel; lia | simpl in Hfuel; lia |];
        simpl;
        rewrite (proj1 (c_block_roundtrip_aux b1) n2 (CTRBrace :: rest));
          [reflexivity | simpl in Hfuel; lia | destruct Hwf; exact H].
      * destruct in_then.
        -- destruct (stmt_has_dangling_else (CSIf c1 t1 e1)) eqn:Hd1.
           ++ simpl. rewrite <- app_assoc. simpl.
              pose proof (Hstmts n rest ltac:(lia) Hwf) as Hgo.
              simpl in Hgo. rewrite app_nil_r in Hgo. exact Hgo.
           ++ simpl.
              pose proof (IH_s1 n rest
                ltac:(cbn [c_block_fuel] in Hfuel; lia) (proj1 Hwf) ltac:(intros _; reflexivity)) as Hgo.
              destruct e1; simpl in Hgo |- *; rewrite Hgo; reflexivity.
        -- simpl.
           pose proof (IH_s1 n rest
             ltac:(cbn [c_block_fuel] in Hfuel; lia) (proj1 Hwf) (Hde eq_refl)) as Hgo.
           destruct e1; simpl in Hgo |- *; rewrite Hgo; reflexivity.
      * destruct in_then.
        -- simpl. rewrite <- app_assoc. simpl.
           pose proof (Hstmts n rest ltac:(lia) Hwf) as Hgo.
           simpl in Hgo. rewrite app_nil_r in Hgo. exact Hgo.
        -- simpl.
           pose proof (IH_s1 n rest
             ltac:(cbn [c_block_fuel] in Hfuel; lia) (proj1 Hwf) (Hde eq_refl)) as Hgo.
           simpl in Hgo |- *; rewrite Hgo; reflexivity.
      * destruct in_then.
        -- destruct (stmt_has_dangling_else (CSLoop f1 c1 b1)) eqn:Hd1.
           ++ simpl. rewrite <- app_assoc. simpl.
              pose proof (Hstmts n rest ltac:(lia) Hwf) as Hgo.
              simpl in Hgo. rewrite app_nil_r in Hgo. exact Hgo.
           ++ simpl.
              pose proof (IH_s1 n rest
                ltac:(cbn [c_block_fuel] in Hfuel; lia) (proj1 Hwf) ltac:(intros _; reflexivity)) as Hgo.
              simpl in Hgo |- *; rewrite Hgo; reflexivity.
        -- simpl.
           pose proof (IH_s1 n rest
             ltac:(cbn [c_block_fuel] in Hfuel; lia) (proj1 Hwf) (Hde eq_refl)) as Hgo.
           simpl in Hgo |- *; rewrite Hgo; reflexivity.
    + simpl. rewrite <- !app_assoc. simpl.
      pose proof (Hstmts n rest ltac:(lia) Hwf) as Hgo.
      simpl in Hgo. rewrite <- !app_assoc in Hgo. exact Hgo.
Qed.

Fixpoint c_stmt_fuel_le_len (s : c_stmt) {struct s} :
  (c_stmt_fuel s <= 3 * length (print_c_stmt_with block_has_dangling_else s))%nat
with c_block_fuel_le_len (blk : c_block) {struct blk} :
  (c_block_fuel blk <= 3 * length (print_c_stmts_with block_has_dangling_else blk) + 1)%nat /\
  (forall in_then,
    (c_block_fuel blk <= 3 * length (print_c_branch_with block_has_dangling_else in_then blk) + 1)%nat).
Proof.
  - destruct s as [v | | l | blk | c t e | c t ge | is_for c body]; simpl; try lia.
    + rewrite length_app. simpl. pose proof (proj1 (c_block_fuel_le_len blk)). lia.
    + pose proof (c_block_fuel_le_len e) as IH_e.
      destruct e as [| e0 er].
      * simpl. pose proof (proj2 (c_block_fuel_le_len t) false). lia.
      * cbn [c_stmt_fuel print_c_stmt_with length]. rewrite !length_app. cbn [length].
        pose proof (proj2 (c_block_fuel_le_len t) true).
        pose proof (proj2 IH_e false). lia.
    + rewrite !length_app. simpl.
      pose proof (proj2 (c_block_fuel_le_len t) true).
      pose proof (proj2 (c_block_fuel_le_len ge) false). lia.
    + pose proof (proj2 (c_block_fuel_le_len body) false). lia.
  - assert (Hst : (c_block_fuel blk <= 3 * length (print_c_stmts_with block_has_dangling_else blk) + 1)%nat).
    { destruct blk as [| s sr]; simpl; [lia |].
      rewrite length_app.
      pose proof (c_stmt_fuel_le_len s).
      pose proof (proj1 (c_block_fuel_le_len sr)).
      assert (Hpos : (1 <= length (print_c_stmt_with block_has_dangling_else s))%nat).
      { destruct s; simpl; try lia. destruct e; simpl; lia. }
      lia. }
    split; [exact Hst |].
    intro in_then. destruct blk as [| s1 [| s2 sr]]; simpl; [lia | |].
    + pose proof (c_stmt_fuel_le_len s1) as IH_s1.
      assert (Hpos : (1 <= length (print_c_stmt_with block_has_dangling_else s1))%nat)
        by (destruct s1; simpl; try lia; destruct e; simpl; lia).
      destruct s1 as [v1 | | l1 | b1 | c1 t1 e1 | c1 t1 ge1 | f1 c1 b1];
        [ | | |
          simpl; rewrite length_app; simpl; pose proof (proj1 (c_block_fuel_le_len b1)); lia
          | | | ];
        (cbn [c_block_fuel print_c_branch_with];
         destruct in_then;
         [destruct (stmt_has_dangling_else _);
          [cbn [length]; rewrite length_app; cbn [length]; lia | lia]
         | lia]).
    + rewrite !length_app. simpl.
      pose proof (c_stmt_fuel_le_len s1).
      pose proof (c_stmt_fuel_le_len s2).
      pose proof (proj1 (c_block_fuel_le_len sr)). lia.
Qed.

Theorem c_stmt_dangling_else_roundtrip : forall s,
  wf_c_stmt s ->
  parse_c_stmt (print_c_stmt s) = KOk s.
Proof.
  intros s Hwf. unfold parse_c_stmt, print_c_stmt.
  rewrite <- (app_nil_r (print_c_stmt_with block_has_dangling_else s)).
  rewrite c_stmt_roundtrip_aux; [reflexivity | | exact Hwf | discriminate].
  rewrite app_nil_r. pose proof (c_stmt_fuel_le_len s). lia.
Qed.

Fixpoint eval_c_stmt (fuel : nat) (cond_val : Z -> bool) (x : Z) (s : c_stmt)
  : (Z * bool) :=
  match fuel with
  | O => (x, false)
  | S n =>
      match s with
      | CSAssign v => (v, false)
      | CSBreak => (x, true)
      | CSGoto _ => (x, false)
      | CSBlock blk => eval_c_block n cond_val x blk
      | CSIf c t e =>
          if cond_val c then eval_c_block n cond_val x t else eval_c_block n cond_val x e
      | CSIfGhostElse c t ge =>
          if cond_val c then eval_c_block n cond_val x t else eval_c_block n cond_val x ge
      | CSLoop _ c body =>
          if cond_val c then
            let '(x1, brk) := eval_c_block n cond_val x body in
            if brk then (x1, false) else eval_c_stmt n cond_val x1 s
          else (x, false)
      end
  end
with eval_c_block (fuel : nat) (cond_val : Z -> bool) (x : Z) (blk : c_block)
  : (Z * bool) :=
  match fuel with
  | O => (x, false)
  | S n =>
      match blk with
      | CBNil => (x, false)
      | CBCons s rest =>
          let '(x1, brk) := eval_c_stmt n cond_val x s in
          if brk then (x1, true) else eval_c_block n cond_val x1 rest
      end
  end.

Definition witness_dangling_else_loop : c_stmt :=
  CSIf 1 (CBCons (CSLoop false 2 (CBCons (CSIf 3 (CBCons CSBreak CBNil) CBNil) CBNil)) CBNil)
         (CBCons (CSAssign 2) CBNil).

Definition witness_dangling_else_for : c_stmt :=
  CSIf 1 (CBCons (CSLoop true 2 (CBCons (CSIf 3 (CBCons CSBreak CBNil) CBNil) CBNil)) CBNil)
         (CBCons (CSAssign 2) CBNil).

Definition witness_dangling_else_ghost : c_stmt :=
  CSIfGhostElse 1 (CBCons (CSLoop false 2 (CBCons (CSIf 3 (CBCons CSBreak CBNil) CBNil) CBNil)) CBNil)
                  (CBCons (CSAssign 2) CBNil).

Theorem ksa_print_01_upstream_misbinds_else_in_while :
  parse_c_stmt (print_c_stmt_upstream witness_dangling_else_loop) =
    KOk (CSIf 1 (CBCons (CSLoop false 2 (CBCons (CSIf 3 (CBCons CSBreak CBNil) (CBCons (CSAssign 2) CBNil)) CBNil)) CBNil) CBNil) /\
  parse_c_stmt (print_c_stmt_upstream witness_dangling_else_loop) <>
    KOk witness_dangling_else_loop.
Proof.
  split; [reflexivity | discriminate].
Qed.

Theorem ksa_print_01_upstream_runtime_divergence :
  let env := fun c : Z => if Z.eqb c 1 then false else if Z.eqb c 2 then true else false in
  fst (eval_c_stmt 10 env 0 witness_dangling_else_loop) = 2 /\
  match parse_c_stmt (print_c_stmt_upstream witness_dangling_else_loop) with
  | KOk s' => fst (eval_c_stmt 10 env 0 s') = 0
  | KErr _ => False
  end.
Proof.
  split; reflexivity.
Qed.

Theorem ksa_print_01_upstream_misbinds_for_and_ghost :
  parse_c_stmt (print_c_stmt_upstream witness_dangling_else_for) <>
    KOk witness_dangling_else_for /\
  parse_c_stmt (print_c_stmt_upstream witness_dangling_else_ghost) <>
    KOk witness_dangling_else_ghost.
Proof.
  split; discriminate.
Qed.

(** ========================================================================= *)
(** * Section 2: ACSL TCast Coercion & Precedence (KSA-PRINT-02, GH #402)     *)
(** ========================================================================= *)

Inductive ltype : Type := LTInt | LTInteger | LTReal | LTBool | LTSet.

Definition ltype_eqb (t1 t2 : ltype) : bool :=
  match t1, t2 with
  | LTInt, LTInt | LTInteger, LTInteger | LTReal, LTReal
  | LTBool, LTBool | LTSet, LTSet => true
  | _, _ => false
  end.

Lemma ltype_eqb_iff : forall t1 t2, ltype_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; discriminate.
Qed.

Definition is_plain_arithmetic (ty : ltype) : bool :=
  match ty with LTInt | LTInteger | LTReal => true | _ => false end.

Definition is_plain_integral (ty : ltype) : bool :=
  match ty with LTInt | LTInteger => true | _ => false end.

(** Faithful upstream model of cil.ml:2836-2842 (no_op_coerce). *)
Definition no_op_coerce_upstream (ty t_ty : ltype) : bool :=
  match ty with
  | LTReal => is_plain_arithmetic t_ty
  | LTInteger => is_plain_integral t_ty
  | LTBool => ltype_eqb t_ty LTBool
  | LTSet => true
  | LTInt => false
  end.

Definition should_print_coerce_upstream (dbg : bool) (ty t_ty : ltype) : bool :=
  negb (no_op_coerce_upstream ty t_ty) || dbg.

(** Verified coercion predicate: preserves every type-changing explicit cast. *)
Definition should_print_coerce (dbg : bool) (ty t_ty : ltype) : bool :=
  negb (ltype_eqb ty t_ty) || dbg.

Inductive lt_binop : Type := LBAdd | LBDiv | LBBitOr.

Inductive lterm : Type :=
| LTConst (v : Z)
| LTVar (id : Z) (ty : ltype)
| LTBin (op : lt_binop) (e1 e2 : lterm)
| LTApp (overloaded : bool) (fn_id : Z) (arg : lterm)
| LTCoerce (ty : ltype) (e : lterm).

Fixpoint lterm_type (t : lterm) : ltype :=
  match t with
  | LTConst _ => LTInteger
  | LTVar _ ty => ty
  | LTBin LBBitOr _ _ => LTInteger
  | LTBin _ e1 e2 =>
      if ltype_eqb (lterm_type e1) LTReal || ltype_eqb (lterm_type e2) LTReal
      then LTReal else LTInteger
  | LTApp _ _ _ => LTInteger
  | LTCoerce ty _ => ty
  end.

Fixpoint lterm_well_typed (t : lterm) : bool :=
  match t with
  | LTConst _ => true
  | LTVar _ ty => is_plain_arithmetic ty
  | LTBin LBBitOr e1 e2 =>
      lterm_well_typed e1 && lterm_well_typed e2 &&
      is_plain_integral (lterm_type e1) && is_plain_integral (lterm_type e2)
  | LTBin _ e1 e2 =>
      lterm_well_typed e1 && lterm_well_typed e2 &&
      is_plain_arithmetic (lterm_type e1) && is_plain_arithmetic (lterm_type e2)
  | LTApp _ _ arg => lterm_well_typed arg && is_plain_arithmetic (lterm_type arg)
  | LTCoerce ty e =>
      lterm_well_typed e && is_plain_arithmetic ty && is_plain_arithmetic (lterm_type e)
  end.

Definition rat_add (a b : Z * Z) : Z * Z :=
  let '(n1, d1) := a in let '(n2, d2) := b in (n1 * d2 + n2 * d1, d1 * d2).

Definition rat_div (a b : Z * Z) : Z * Z :=
  let '(n1, d1) := a in let '(n2, d2) := b in
  if Z.eqb n2 0 then (0, 1)
  else if Z.ltb n2 0 then (-(n1 * d2), -(d1 * n2))
  else (n1 * d2, d1 * n2).

Fixpoint eval_lterm (env : Z -> Z) (t : lterm) : Z * Z :=
  match t with
  | LTConst v => (v, 1)
  | LTVar id _ => (env id, 1)
  | LTBin LBAdd e1 e2 => rat_add (eval_lterm env e1) (eval_lterm env e2)
  | LTBin LBDiv e1 e2 =>
      let v1 := eval_lterm env e1 in let v2 := eval_lterm env e2 in
      if ltype_eqb (lterm_type e1) LTReal || ltype_eqb (lterm_type e2) LTReal
      then rat_div v1 v2
      else if Z.eqb (fst v2) 0 then (0, 1) else (Z.quot (fst v1) (fst v2), 1)
  | LTBin LBBitOr e1 e2 =>
      (Z.lor (fst (eval_lterm env e1)) (fst (eval_lterm env e2)), 1)
  | LTApp true fn arg =>
      if Z.eqb fn 1 then
        match lterm_type arg with LTReal => (2, 1) | _ => (1, 1) end
      else
        match lterm_type arg with LTInt => (10, 1) | LTInteger => (20, 1) | _ => (30, 1) end
  | LTApp false _ arg => eval_lterm env arg
  | LTCoerce _ e => eval_lterm env e
  end.

(** Frama-C Precedence convention: smaller number = tighter binding. *)
Definition LPREC_ATOM : Z := 0.
Definition LPREC_CAST : Z := 30.
Definition LPREC_DIV : Z := 40.
Definition LPREC_ADD : Z := 50.
Definition LPREC_COMP : Z := 70.
Definition LPREC_BITOR : Z := 75.
Definition LPREC_COND : Z := 85.
Definition LPREC_LET : Z := 90.
Definition LPREC_MAX : Z := 100.

Definition lt_binop_prec (op : lt_binop) : Z :=
  match op with LBDiv => LPREC_DIV | LBAdd => LPREC_ADD | LBBitOr => LPREC_BITOR end.

Definition lterm_prec (t : lterm) : Z :=
  match t with
  | LTConst _ | LTVar _ _ | LTApp _ _ _ => LPREC_ATOM
  | LTCoerce _ _ => LPREC_CAST
  | LTBin op _ _ => lt_binop_prec op
  end.

Fixpoint lterm_printed_prec (dbg : bool) (t : lterm) : Z :=
  match t with
  | LTCoerce ty e =>
      if should_print_coerce dbg ty (lterm_type e) then LPREC_CAST
      else lterm_printed_prec dbg e
  | _ => lterm_prec t
  end.

(** Faithful upstream cil_printer.ml:353: TCast(true,_,e) has prec(e) + 1. *)
Definition tcast_prec_upstream (e : lterm) : Z := lterm_prec e + 1.

Inductive lt_tok : Type :=
| LTTConst (v : Z)
| LTTVar (id : Z)
| LTTApp (overloaded : bool) (fn_id : Z)
| LTTCast (ty : ltype)
| LTTBin (op : lt_binop)
| LTTLParen
| LTTRParen.

Definition lt_next_prec (ts : list lt_tok) : Z :=
  match ts with LTTBin op :: _ => lt_binop_prec op | _ => 1000 end.

Definition wrap_lt_parens (need : bool) (ts : list lt_tok) : list lt_tok :=
  if need then [LTTLParen] ++ ts ++ [LTTRParen] else ts.

Fixpoint print_lterm_raw (dbg : bool) (t : lterm) : list lt_tok :=
  match t with
  | LTConst v => [LTTConst v]
  | LTVar id _ => [LTTVar id]
  | LTBin op e1 e2 =>
      let p := lt_binop_prec op in
      wrap_lt_parens (Z.leb (p + 1) (lterm_printed_prec dbg e1)) (print_lterm_raw dbg e1)
        ++ [LTTBin op]
        ++ wrap_lt_parens (Z.leb p (lterm_printed_prec dbg e2)) (print_lterm_raw dbg e2)
  | LTApp ov fn arg =>
      [LTTApp ov fn; LTTLParen] ++ print_lterm_raw dbg arg ++ [LTTRParen]
  | LTCoerce ty e =>
      if should_print_coerce dbg ty (lterm_type e)
      then LTTCast ty :: wrap_lt_parens (Z.leb (LPREC_CAST + 1) (lterm_printed_prec dbg e)) (print_lterm_raw dbg e)
      else print_lterm_raw dbg e
  end.

Definition print_lterm_ctx (dbg : bool) (ctx_prec : Z) (t : lterm) : list lt_tok :=
  wrap_lt_parens (Z.leb ctx_prec (lterm_printed_prec dbg t)) (print_lterm_raw dbg t).

Fixpoint print_lterm_upstream_raw (dbg : bool) (t : lterm) : list lt_tok :=
  match t with
  | LTConst v => [LTTConst v]
  | LTVar id _ => [LTTVar id]
  | LTBin op e1 e2 =>
      let p := lt_binop_prec op in
      wrap_lt_parens (Z.leb (p + 1) (lterm_prec e1)) (print_lterm_upstream_raw dbg e1)
        ++ [LTTBin op]
        ++ wrap_lt_parens (Z.leb p (lterm_prec e2)) (print_lterm_upstream_raw dbg e2)
  | LTApp ov fn arg =>
      [LTTApp ov fn; LTTLParen] ++ print_lterm_upstream_raw dbg arg ++ [LTTRParen]
  | LTCoerce ty e =>
      if should_print_coerce_upstream dbg ty (lterm_type e)
      then LTTCast ty :: wrap_lt_parens (Z.leb (tcast_prec_upstream e) (lterm_prec e)) (print_lterm_upstream_raw dbg e)
      else print_lterm_upstream_raw dbg e
  end.

Fixpoint parse_lterm_prec (ty_env : Z -> ltype) (fuel : nat) (max_prec : Z) (ts : list lt_tok)
  : ksa_res (lterm * list lt_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match parse_lterm_primary ty_env n ts with
      | KOk (lhs, r1) => parse_lterm_infix ty_env n max_prec lhs r1
      | KErr e => KErr e
      end
  end
with parse_lterm_primary (ty_env : Z -> ltype) (fuel : nat) (ts : list lt_tok)
  : ksa_res (lterm * list lt_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | LTTConst v :: rest => KOk (LTConst v, rest)
      | LTTVar id :: rest => KOk (LTVar id (ty_env id), rest)
      | LTTApp ov fn :: LTTLParen :: rest =>
          match parse_lterm_prec ty_env n LPREC_MAX rest with
          | KOk (arg, LTTRParen :: r1) => KOk (LTApp ov fn arg, r1)
          | KOk _ => KErr KErrSyntax
          | KErr e => KErr e
          end
      | LTTCast ty :: rest =>
          match parse_lterm_prec ty_env n LPREC_CAST rest with
          | KOk (e, r1) => KOk (LTCoerce ty e, r1)
          | KErr e => KErr e
          end
      | LTTLParen :: rest =>
          match parse_lterm_prec ty_env n LPREC_MAX rest with
          | KOk (e, LTTRParen :: r1) => KOk (e, r1)
          | KOk _ => KErr KErrSyntax
          | KErr e => KErr e
          end
      | _ => KErr KErrSyntax
      end
  end
with parse_lterm_infix (ty_env : Z -> ltype) (fuel : nat) (max_prec : Z)
  (lhs : lterm) (ts : list lt_tok) : ksa_res (lterm * list lt_tok) :=
  match fuel with
  | O => KErr KErrParse
  | S n =>
      match ts with
      | LTTBin op :: rest =>
          let p := lt_binop_prec op in
          if Z.leb p max_prec then
            match parse_lterm_prec ty_env n (p - 1) rest with
            | KOk (rhs, r1) => parse_lterm_infix ty_env n max_prec (LTBin op lhs rhs) r1
            | KErr e => KErr e
            end
          else KOk (lhs, ts)
      | _ => KOk (lhs, ts)
      end
  end.

Definition parse_lterm (ty_env : Z -> ltype) (ts : list lt_tok) : ksa_res lterm :=
  match parse_lterm_prec ty_env (8 * length ts + 10)%nat LPREC_MAX ts with
  | KOk (t, []) => if lterm_well_typed t then KOk t else KErr KErrTypeMismatch
  | KOk _ => KErr KErrSyntax
  | KErr e => KErr e
  end.

Fixpoint lterm_vars_match (ty_env : Z -> ltype) (t : lterm) : Prop :=
  match t with
  | LTConst _ => True
  | LTVar id ty => ty_env id = ty
  | LTBin _ e1 e2 => lterm_vars_match ty_env e1 /\ lterm_vars_match ty_env e2
  | LTApp _ _ arg | LTCoerce _ arg => lterm_vars_match ty_env arg
  end.

Fixpoint lterm_fuel (dbg : bool) (t : lterm) : nat :=
  match t with
  | LTConst _ | LTVar _ _ => 3%nat
  | LTBin _ e1 e2 => (lterm_fuel dbg e1 + lterm_fuel dbg e2 + 6)%nat
  | LTApp _ _ arg => (lterm_fuel dbg arg + 6)%nat
  | LTCoerce ty e =>
      if should_print_coerce dbg ty (lterm_type e)
      then (lterm_fuel dbg e + 6)%nat
      else lterm_fuel dbg e
  end.

Fixpoint lterm_norm (dbg : bool) (t : lterm) : lterm :=
  match t with
  | LTConst v => LTConst v
  | LTVar id ty => LTVar id ty
  | LTBin op e1 e2 => LTBin op (lterm_norm dbg e1) (lterm_norm dbg e2)
  | LTApp ov fn arg => LTApp ov fn (lterm_norm dbg arg)
  | LTCoerce ty e =>
      if should_print_coerce dbg ty (lterm_type e)
      then LTCoerce ty (lterm_norm dbg e)
      else lterm_norm dbg e
  end.

Lemma lterm_printed_prec_bounds : forall dbg t,
  0 <= lterm_printed_prec dbg t <= LPREC_BITOR.
Proof.
  intros dbg t. induction t; simpl;
    try (destruct op; simpl);
    try (unfold LPREC_ATOM, LPREC_CAST, LPREC_DIV, LPREC_ADD, LPREC_BITOR; lia).
  destruct (should_print_coerce dbg ty (lterm_type t));
    [unfold LPREC_CAST, LPREC_BITOR; lia | exact IHt].
Qed.

Lemma parse_lterm_infix_stop : forall ty_env n max_prec lhs rest,
  max_prec < lt_next_prec rest ->
  parse_lterm_infix ty_env (S n) max_prec lhs rest = KOk (lhs, rest).
Proof.
  intros ty_env n max_prec lhs [| tk tr] Hlt; simpl in *; [reflexivity |].
  destruct tk; try reflexivity.
  destruct (Z.leb (lt_binop_prec op) max_prec) eqn:E; [apply Z.leb_le in E; lia | reflexivity].
Qed.

Lemma lterm_norm_preserves_type : forall dbg t,
  lterm_type (lterm_norm dbg t) = lterm_type t.
Proof.
  intros dbg t. induction t; simpl; try reflexivity.
  - destruct op; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity.
  - destruct (should_print_coerce dbg ty (lterm_type t)) eqn:E; [reflexivity |].
    unfold should_print_coerce in E.
    rewrite orb_false_iff, negb_false_iff, ltype_eqb_iff in E.
    destruct E as [Heq _]. rewrite IHt. exact (eq_sym Heq).
Qed.

Lemma lterm_norm_preserves_wt : forall dbg t,
  lterm_well_typed t = true -> lterm_well_typed (lterm_norm dbg t) = true.
Proof.
  intros dbg t. induction t; intro Hwt; simpl in *; try exact Hwt.
  - destruct op; simpl in *; repeat rewrite andb_true_iff in *;
      rewrite !lterm_norm_preserves_type; tauto.
  - repeat rewrite andb_true_iff in *; rewrite !lterm_norm_preserves_type; tauto.
  - destruct (should_print_coerce dbg ty (lterm_type t)); simpl;
      repeat rewrite andb_true_iff in *; try rewrite !lterm_norm_preserves_type; tauto.
Qed.

Lemma lterm_norm_preserves_eval : forall dbg env t,
  eval_lterm env (lterm_norm dbg t) = eval_lterm env t.
Proof.
  intros dbg env t. induction t; simpl; try reflexivity.
  - destruct op; simpl; try rewrite !lterm_norm_preserves_type; rewrite IHt1, IHt2; reflexivity.
  - destruct overloaded; [rewrite lterm_norm_preserves_type; reflexivity | exact IHt].
  - destruct (should_print_coerce dbg ty (lterm_type t)); simpl; exact IHt.
Qed.

Lemma lterm_print_parse_aux : forall ty_env dbg t,
  lterm_vars_match ty_env t ->
  forall max_prec rest fuel,
    (lterm_fuel dbg t <= fuel)%nat ->
    lterm_printed_prec dbg t <= max_prec ->
    lterm_printed_prec dbg t <= lt_next_prec rest ->
    exists fuel',
      (fuel - lterm_fuel dbg t <= fuel')%nat /\
      parse_lterm_prec ty_env fuel max_prec (print_lterm_raw dbg t ++ rest) =
        parse_lterm_infix ty_env fuel' max_prec (lterm_norm dbg t) rest.
Proof.
  intros ty_env dbg t.
  induction t as [v | id ty | op e1 IH1 e2 IH2 | ov fn arg IH | ty e IH];
    intros Hvm max_prec rest fuel Hfuel Hmp Hnext.
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia.
    exists (S n). split; [simpl; lia | reflexivity].
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia.
    simpl in Hvm. exists (S n). split; [simpl; lia | simpl; rewrite Hvm; reflexivity].
  - destruct Hvm as [Hvm1 Hvm2]. simpl in Hfuel, Hmp, Hnext. simpl.
    set (p := lt_binop_prec op). rewrite <- !app_assoc. simpl.
    fold (print_lterm_ctx dbg (p + 1) e1) (print_lterm_ctx dbg p e2).
    set (tail_e1 := LTTBin op :: print_lterm_ctx dbg p e2 ++ rest).
    assert (H1 : exists f1, (fuel - lterm_fuel dbg e1 - 2 <= f1)%nat /\
      parse_lterm_prec ty_env fuel max_prec (print_lterm_ctx dbg (p + 1) e1 ++ tail_e1) =
      parse_lterm_infix ty_env f1 max_prec (lterm_norm dbg e1) tail_e1).
    { unfold print_lterm_ctx, wrap_lt_parens.
      destruct (Z.leb (p + 1) (lterm_printed_prec dbg e1)) eqn:Ep1.
      - destruct fuel as [| [| n]]; try lia.
        cbn [parse_lterm_prec parse_lterm_primary app]. rewrite <- !app_assoc. cbn [app].
        destruct (IH1 Hvm1 LPREC_MAX (LTTRParen :: tail_e1) n) as [f1 [Hf1 Heq1]];
          [lia | pose proof (lterm_printed_prec_bounds dbg e1); unfold LPREC_MAX, LPREC_BITOR in *; lia
               | pose proof (lterm_printed_prec_bounds dbg e1); simpl; unfold LPREC_BITOR in *; lia |].
        rewrite Heq1. destruct f1 as [| f1']; [lia |].
        rewrite parse_lterm_infix_stop; [| simpl; unfold LPREC_MAX; lia].
        exists (S n). split; [lia | reflexivity].
      - apply Z.leb_gt in Ep1.
        destruct (IH1 Hvm1 max_prec tail_e1 fuel) as [f1 [Hf1 Heq1]];
          [lia | lia | unfold tail_e1; simpl; fold p; lia |].
        exists f1. split; [lia | exact Heq1]. }
    destruct H1 as [f1 [Hf1 Heq1]]. rewrite Heq1.
    unfold tail_e1. destruct f1 as [| f1']; [lia |]. simpl. fold p.
    destruct (Z.leb p max_prec) eqn:Epm; [| apply Z.leb_gt in Epm; lia].
    assert (H2 : parse_lterm_prec ty_env f1' (p - 1) (print_lterm_ctx dbg p e2 ++ rest) =
                 KOk (lterm_norm dbg e2, rest)).
    { unfold print_lterm_ctx, wrap_lt_parens.
      destruct (Z.leb p (lterm_printed_prec dbg e2)) eqn:Ep2.
      - destruct f1' as [| [| m]]; try lia.
        cbn [parse_lterm_prec parse_lterm_primary app]. rewrite <- app_assoc. cbn [app].
        destruct (IH2 Hvm2 LPREC_MAX (LTTRParen :: rest) m) as [f2 [Hf2 Heq2]];
          [lia | pose proof (lterm_printed_prec_bounds dbg e2); unfold LPREC_MAX, LPREC_BITOR in *; lia
               | pose proof (lterm_printed_prec_bounds dbg e2); simpl; unfold LPREC_BITOR in *; lia |].
        rewrite Heq2. destruct f2 as [| f2']; [lia |].
        rewrite parse_lterm_infix_stop; [| simpl; unfold LPREC_MAX; lia].
        rewrite parse_lterm_infix_stop; [reflexivity | lia].
      - apply Z.leb_gt in Ep2.
        destruct (IH2 Hvm2 (p - 1) rest f1') as [f2 [Hf2 Heq2]]; [lia | lia | lia |].
        rewrite Heq2. destruct f2 as [| f2']; [lia |].
        rewrite parse_lterm_infix_stop; [reflexivity | lia]. }
    rewrite H2. exists f1'. split; [simpl; lia | reflexivity].
  - destruct fuel as [| [| n]]; simpl in Hfuel; try lia.
    cbn [print_lterm_raw parse_lterm_prec parse_lterm_primary app]. rewrite <- app_assoc. cbn [app].
    destruct (IH Hvm LPREC_MAX (LTTRParen :: rest) n) as [f1 [Hf1 Heq1]];
      [lia | pose proof (lterm_printed_prec_bounds dbg arg); unfold LPREC_MAX, LPREC_BITOR in *; lia
           | pose proof (lterm_printed_prec_bounds dbg arg); simpl; unfold LPREC_BITOR in *; lia |].
    rewrite Heq1. destruct f1 as [| f1']; [lia |].
    rewrite parse_lterm_infix_stop; [| simpl; unfold LPREC_MAX; lia].
    exists (S n). split; [cbn [lterm_fuel]; lia | reflexivity].
  - simpl in Hfuel, Hmp, Hnext. cbn [print_lterm_raw lterm_norm].
    destruct (should_print_coerce dbg ty (lterm_type e)) eqn:Esc.
    + destruct fuel as [| [| n]]; try lia.
      cbn [parse_lterm_prec parse_lterm_primary app].
      fold (print_lterm_ctx dbg (LPREC_CAST + 1) e).
      assert (Hlt_cast : LPREC_CAST < lt_next_prec rest).
      { destruct rest as [| tk tr]; simpl; unfold LPREC_CAST; try lia.
        destruct tk; try lia. destruct op; simpl; unfold LPREC_DIV, LPREC_ADD, LPREC_BITOR; lia. }
      assert (Hinner : parse_lterm_prec ty_env n LPREC_CAST (print_lterm_ctx dbg (LPREC_CAST + 1) e ++ rest) =
                       KOk (lterm_norm dbg e, rest)).
      { unfold print_lterm_ctx, wrap_lt_parens.
        destruct (Z.leb (LPREC_CAST + 1) (lterm_printed_prec dbg e)) eqn:Epe.
        - destruct n as [| [| m]]; try lia.
          cbn [parse_lterm_prec parse_lterm_primary app]. rewrite <- app_assoc. cbn [app].
          destruct (IH Hvm LPREC_MAX (LTTRParen :: rest) m) as [f1 [Hf1 Heq1]];
            [lia | pose proof (lterm_printed_prec_bounds dbg e); unfold LPREC_MAX, LPREC_BITOR in *; lia
                 | pose proof (lterm_printed_prec_bounds dbg e); simpl; unfold LPREC_BITOR in *; lia |].
          rewrite Heq1. destruct f1 as [| f1']; [lia |].
          rewrite parse_lterm_infix_stop; [| simpl; unfold LPREC_MAX; lia].
          rewrite parse_lterm_infix_stop; [reflexivity | exact Hlt_cast].
        - apply Z.leb_gt in Epe.
          destruct (IH Hvm LPREC_CAST rest n) as [f1 [Hf1 Heq1]]; [lia | lia | lia |].
          rewrite Heq1. destruct f1 as [| f1']; [lia |].
          rewrite parse_lterm_infix_stop; [reflexivity | exact Hlt_cast]. }
      rewrite Hinner. exists (S n). split; [cbn [lterm_fuel]; rewrite Esc; lia | reflexivity].
    + destruct (IH Hvm max_prec rest fuel) as [f1 [Hf1 Heq1]]; [lia | lia | lia |].
      exists f1. split; [cbn [lterm_fuel]; rewrite Esc; lia | exact Heq1].
Qed.

Lemma lterm_fuel_le_len : forall dbg t,
  (lterm_fuel dbg t <= 8 * length (print_lterm_raw dbg t))%nat.
Proof.
  intros dbg t.
  assert (Hwrap : forall b ts, (length ts <= length (wrap_lt_parens b ts))%nat).
  { intros [] ts; unfold wrap_lt_parens; [rewrite !length_app; simpl; lia | lia]. }
  induction t; simpl; try lia.
  - rewrite !length_app. simpl.
    pose proof (Hwrap (Z.leb (lt_binop_prec op + 1) (lterm_printed_prec dbg t1)) (print_lterm_raw dbg t1)).
    pose proof (Hwrap (Z.leb (lt_binop_prec op) (lterm_printed_prec dbg t2)) (print_lterm_raw dbg t2)). lia.
  - rewrite !length_app. simpl. lia.
  - destruct (should_print_coerce dbg ty (lterm_type t)); [| exact IHt].
    cbn [length]. pose proof (Hwrap (Z.leb 31 (lterm_printed_prec dbg t)) (print_lterm_raw dbg t)). lia.
Qed.

Theorem lterm_print_parse_preserves_type_and_eval : forall ty_env env dbg t,
  lterm_well_typed t = true ->
  lterm_vars_match ty_env t ->
  exists t',
    parse_lterm ty_env (print_lterm_raw dbg t) = KOk t' /\
    lterm_type t' = lterm_type t /\
    eval_lterm env t' = eval_lterm env t.
Proof.
  intros ty_env env dbg t Hwt Hvm.
  exists (lterm_norm dbg t). repeat split.
  - unfold parse_lterm.
    rewrite <- (app_nil_r (print_lterm_raw dbg t)).
    destruct (lterm_print_parse_aux ty_env dbg t Hvm LPREC_MAX [] (8 * length (print_lterm_raw dbg t ++ []) + 10)%nat)
      as [f' [Hf' Heq]].
    + rewrite app_nil_r. pose proof (lterm_fuel_le_len dbg t). lia.
    + pose proof (lterm_printed_prec_bounds dbg t). unfold LPREC_MAX, LPREC_BITOR in *. lia.
    + pose proof (lterm_printed_prec_bounds dbg t). simpl. unfold LPREC_BITOR in *. lia.
    + rewrite Heq. destruct f' as [| f1].
      * rewrite app_nil_r in Hf'. pose proof (lterm_fuel_le_len dbg t). lia.
      * rewrite parse_lterm_infix_stop; [| simpl; unfold LPREC_MAX; lia].
        rewrite (lterm_norm_preserves_wt dbg t Hwt). reflexivity.
  - apply lterm_norm_preserves_type.
  - apply lterm_norm_preserves_eval.
Qed.

Definition tcast_ty_env (_ : Z) : ltype := LTInt.
Definition tcast_val_env (id : Z) : Z := if Z.eqb id 0 then 3 else 2.

Definition witness_tcast_div : lterm :=
  LTBin LBDiv (LTCoerce LTReal (LTVar 0 LTInt)) (LTVar 1 LTInt).

Definition witness_tcast_overload_real : lterm :=
  LTApp true 1 (LTCoerce LTReal (LTVar 0 LTInt)).

Definition witness_tcast_overload_int : lterm :=
  LTApp true 2 (LTCoerce LTInteger (LTVar 0 LTInt)).

Definition witness_tcast_bitor : lterm :=
  LTCoerce LTReal (LTBin LBBitOr (LTVar 0 LTInt) (LTVar 1 LTInt)).

Theorem ksa_print_02_upstream_flips_div_semantics :
  eval_lterm tcast_val_env witness_tcast_div = (3, 2) /\
  match parse_lterm tcast_ty_env (print_lterm_upstream_raw false witness_tcast_div) with
  | KOk t' => eval_lterm tcast_val_env t' = (1, 1)
  | KErr _ => False
  end.
Proof.
  split; reflexivity.
Qed.

Theorem ksa_print_02_upstream_flips_overloads :
  eval_lterm tcast_val_env witness_tcast_overload_real = (2, 1) /\
  match parse_lterm tcast_ty_env (print_lterm_upstream_raw false witness_tcast_overload_real) with
  | KOk t' => eval_lterm tcast_val_env t' = (1, 1)
  | KErr _ => False
  end /\
  eval_lterm tcast_val_env witness_tcast_overload_int = (20, 1) /\
  match parse_lterm tcast_ty_env (print_lterm_upstream_raw false witness_tcast_overload_int) with
  | KOk t' => eval_lterm tcast_val_env t' = (10, 1)
  | KErr _ => False
  end.
Proof.
  repeat split; reflexivity.
Qed.

Theorem ksa_print_02_upstream_drops_bitor_parens :
  parse_lterm tcast_ty_env (print_lterm_upstream_raw true witness_tcast_bitor) =
    KErr KErrTypeMismatch /\
  parse_lterm tcast_ty_env (print_lterm_raw true witness_tcast_bitor) =
    KOk witness_tcast_bitor.
Proof.
  split; reflexivity.
Qed.

(** ========================================================================= *)
(** * Section 3: If-Goto-Next Elision Contract Safety (KSA-PRINT-03, GH #404) *)
(** ========================================================================= *)

Record stmt_meta : Type := mk_stmt_meta {
  sm_labels : list Z;
  sm_attrs : list Z;
  sm_has_code_annot : bool;
  sm_has_contract : bool;
  sm_is_ghost : bool;
}.

Inductive annot_stmt : Type :=
| ASGoto (m : stmt_meta) (target : Z)
| ASAssign (m : stmt_meta) (v : Z)
| ASIf (m : stmt_meta) (cond : Z) (t e : annot_block) (ghost_else : bool)
with annot_block : Type :=
| ABNil
| ABCons (s : annot_stmt) (rest : annot_block).

Definition annot_stmt_meta (s : annot_stmt) : stmt_meta :=
  match s with ASGoto m _ | ASAssign m _ | ASIf m _ _ _ _ => m end.

Definition meta_has_spec (m : stmt_meta) : bool :=
  sm_has_code_annot m || sm_has_contract m || sm_is_ghost m.

(** Mirrors printer.ml:110-111 may_be_skipped + ghost and attribute safety. *)
Definition may_be_skipped (s : annot_stmt) : bool :=
  let m := annot_stmt_meta s in
  match sm_labels m, sm_attrs m with
  | [], [] => negb (meta_has_spec m)
  | _, _ => false
  end.

(** Faithful upstream cil_printer.ml:1547-1554, 1563-1570: ignores may_be_skipped. *)
Definition is_elidable_goto_upstream (next_id : Z) (print_as_is : bool)
  (blk : annot_block) : bool :=
  if print_as_is then false
  else match blk with
       | ABCons (ASGoto m tgt) ABNil =>
           Z.eqb tgt next_id && match sm_labels m with [] => true | _ => false end
       | _ => false
       end.

(** Verified fix: requires may_be_skipped (no contracts, annotations, ghost, attrs). *)
Definition is_elidable_goto (next_id : Z) (print_as_is : bool)
  (blk : annot_block) : bool :=
  if print_as_is then false
  else match blk with
       | ABCons (ASGoto _ tgt as s) ABNil => Z.eqb tgt next_id && may_be_skipped s
       | _ => false
       end.

Definition elide_if_goto_with (elide_fn : Z -> bool -> annot_block -> bool)
  (next_id : Z) (print_as_is : bool) (s : annot_stmt) : annot_stmt :=
  match s with
  | ASIf m c t e ghost_else =>
      if elide_fn next_id print_as_is e then
        ASIf m c t ABNil false
      else if negb ghost_else && elide_fn next_id print_as_is t then
        ASIf m (- c) e ABNil false
      else
        ASIf m c t e ghost_else
  | _ => s
  end.

Definition elide_if_goto := elide_if_goto_with is_elidable_goto.
Definition elide_if_goto_upstream := elide_if_goto_with is_elidable_goto_upstream.

Fixpoint count_spec_stmts (s : annot_stmt) : nat :=
  let self_c := if meta_has_spec (annot_stmt_meta s) then 1%nat else 0%nat in
  match s with
  | ASGoto _ _ | ASAssign _ _ => self_c
  | ASIf _ _ t e _ => (self_c + count_spec_block t + count_spec_block e)%nat
  end
with count_spec_block (blk : annot_block) : nat :=
  match blk with
  | ABNil => 0%nat
  | ABCons s rest => (count_spec_stmts s + count_spec_block rest)%nat
  end.

Theorem if_goto_elide_preserves_contracts : forall next_id print_as_is s,
  count_spec_stmts (elide_if_goto next_id print_as_is s) = count_spec_stmts s.
Proof.
  intros next_id print_as_is [m tgt | m v | m c t e ge]; try reflexivity.
  unfold elide_if_goto, elide_if_goto_with.
  destruct (is_elidable_goto next_id print_as_is e) eqn:Ee.
  - unfold is_elidable_goto in Ee. destruct print_as_is; [discriminate |].
    destruct e as [| [m0 tgt0 | | ] [| s1 sr]]; try discriminate.
    rewrite andb_true_iff in Ee. destruct Ee as [_ Hskip].
    unfold may_be_skipped in Hskip. simpl in Hskip.
    destruct (sm_labels m0), (sm_attrs m0); try discriminate.
    rewrite negb_true_iff in Hskip. simpl. rewrite Hskip. lia.
  - destruct (negb ge && is_elidable_goto next_id print_as_is t) eqn:Et; [| reflexivity].
    rewrite andb_true_iff in Et. destruct Et as [_ Helt].
    unfold is_elidable_goto in Helt. destruct print_as_is; [discriminate |].
    destruct t as [| [m0 tgt0 | | ] [| s1 sr]]; try discriminate.
    rewrite andb_true_iff in Helt. destruct Helt as [_ Hskip].
    unfold may_be_skipped in Hskip. simpl in Hskip.
    destruct (sm_labels m0), (sm_attrs m0); try discriminate.
    rewrite negb_true_iff in Hskip. simpl. rewrite Hskip. lia.
Qed.

Definition empty_meta : stmt_meta := mk_stmt_meta [] [] false false false.
Definition contract_meta : stmt_meta := mk_stmt_meta [] [] false true false.
Definition ghost_meta : stmt_meta := mk_stmt_meta [] [] false false true.

Definition witness_if_goto_else_contract : annot_stmt :=
  ASIf empty_meta 1 (ABCons (ASAssign empty_meta 1) ABNil)
                    (ABCons (ASGoto contract_meta 99) ABNil) false.

Definition witness_if_goto_then_contract : annot_stmt :=
  ASIf empty_meta 1 (ABCons (ASGoto contract_meta 99) ABNil)
                    (ABCons (ASAssign empty_meta 1) ABNil) false.

Definition witness_if_goto_ghost : annot_stmt :=
  ASIf empty_meta 1 (ABCons (ASAssign empty_meta 1) ABNil)
                    (ABCons (ASGoto ghost_meta 99) ABNil) false.

Theorem ksa_print_03_upstream_drops_else_and_then_contracts :
  count_spec_stmts witness_if_goto_else_contract = 1%nat /\
  count_spec_stmts (elide_if_goto_upstream 99 false witness_if_goto_else_contract) = 0%nat /\
  count_spec_stmts witness_if_goto_then_contract = 1%nat /\
  count_spec_stmts (elide_if_goto_upstream 99 false witness_if_goto_then_contract) = 0%nat /\
  count_spec_stmts witness_if_goto_ghost = 1%nat /\
  count_spec_stmts (elide_if_goto_upstream 99 false witness_if_goto_ghost) = 0%nat.
Proof.
  repeat split; reflexivity.
Qed.
