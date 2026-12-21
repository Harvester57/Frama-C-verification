(** * MultiTuIdExtern: Verified Cross-TU Symbol/Composite ID Bijection and
      Typed Extern-Spec Table Validation.

    Purely constructive, zero custom axioms, all theorems Closed under the
    global context. Represents symbol and composite names as `list Z` (ASCII
    byte codes) for clean Zarith_shim-only OCaml 5.5 extraction. *)

From Stdlib Require Import ZArith Lia Bool List.
From CilClightBridge Require Import CilBridgeTypes.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Multi-TU Interface Types (re-exported by MultiTuLink)                  *)
(* ========================================================================= *)

Record sym_sig : Type := mk_sym_sig {
  ss_id : Z;
  ss_is_func : bool;
  ss_type : btype;
  ss_readonly : bool;
  ss_volatile : bool
}.

Definition sym_sig_eqb (s1 s2 : sym_sig) : bool :=
  Z.eqb (ss_id s1) (ss_id s2) &&
  Bool.eqb (ss_is_func s1) (ss_is_func s2) &&
  btype_eqb (ss_type s1) (ss_type s2) &&
  Bool.eqb (ss_readonly s1) (ss_readonly s2) &&
  Bool.eqb (ss_volatile s1) (ss_volatile s2).

Lemma sym_sig_eqb_eq_aux : forall s1 s2,
  sym_sig_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [id1 fn1 ty1 ro1 vo1] [id2 fn2 ty2 ro2 vo2].
  unfold sym_sig_eqb; simpl.
  split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    repeat match goal with
    | H' : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H'
    | H' : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H'
    | H' : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H'
    end.
    subst. reflexivity.
  - inversion H; subst.
    repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; try apply Bool.eqb_reflx; try apply btype_eqb_refl.
Qed.

Record tu_unit : Type := mk_tu_unit {
  tu_id : Z;
  tu_cil : cil_program;
  tu_clight : clight_program;
  tu_exports : list sym_sig;
  tu_imports : list sym_sig
}.

Fixpoint lookup_sym (ss : list sym_sig) (sid : Z) : option sym_sig :=
  match ss with
  | nil => None
  | s :: tl => if Z.eqb (ss_id s) sid then Some s else lookup_sym tl sid
  end.

(* ========================================================================= *)
(* 2. Cross-TU Symbol & Composite ID Bijection                               *)
(* ========================================================================= *)

Record id_binding : Type := mk_id_binding {
  ib_name : list Z;
  ib_id : Z
}.

Fixpoint name_eqb (n1 n2 : list Z) : bool :=
  match n1, n2 with
  | nil, nil => true
  | c1 :: t1, c2 :: t2 => Z.eqb c1 c2 && name_eqb t1 t2
  | _, _ => false
  end.

Theorem name_eqb_eq : forall n1 n2,
  name_eqb n1 n2 = true <-> n1 = n2.
Proof.
  induction n1 as [|c1 t1 IH]; destruct n2 as [|c2 t2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H. destruct H as [Hc Ht].
    apply Z.eqb_eq in Hc. apply IH in Ht. subst. reflexivity.
  - inversion H; subst. rewrite andb_true_iff.
    split; [apply Z.eqb_refl | apply IH; reflexivity].
Qed.

Lemma name_eqb_refl : forall n, name_eqb n n = true.
Proof.
  intro n. apply name_eqb_eq. reflexivity.
Qed.

Fixpoint lookup_id_by_name (tbl : list id_binding) (nm : list Z) : option Z :=
  match tbl with
  | nil => None
  | b :: tl =>
      if name_eqb (ib_name b) nm then Some (ib_id b)
      else lookup_id_by_name tl nm
  end.

Fixpoint lookup_name_by_id (tbl : list id_binding) (id : Z) : option (list Z) :=
  match tbl with
  | nil => None
  | b :: tl =>
      if Z.eqb (ib_id b) id then Some (ib_name b)
      else lookup_name_by_id tl id
  end.

Fixpoint check_id_bijection (err_ctor : Z -> bridge_error)
  (tbl : list id_binding) : validation_result unit :=
  match tbl with
  | nil => VOk tt
  | b :: tl =>
      match ib_name b with
      | nil => VErr (err_ctor (ib_id b))
      | _ :: _ =>
          if negb (Z.gtb (ib_id b) 0) then
            VErr (err_ctor (ib_id b))
          else
            match lookup_id_by_name tl (ib_name b) with
            | Some _ => VErr (err_ctor (ib_id b))
            | None =>
                match lookup_name_by_id tl (ib_id b) with
                | Some _ => VErr (err_ctor (ib_id b))
                | None => check_id_bijection err_ctor tl
                end
            end
      end
  end.

Fixpoint check_tu_id_agreement (err_ctor : Z -> bridge_error)
  (global_tbl tu_tbl : list id_binding) : validation_result unit :=
  match tu_tbl with
  | nil => VOk tt
  | b :: tl =>
      match ib_name b with
      | nil => VErr (err_ctor (ib_id b))
      | _ :: _ =>
          if negb (Z.gtb (ib_id b) 0) then
            VErr (err_ctor (ib_id b))
          else
            match lookup_id_by_name global_tbl (ib_name b),
                  lookup_name_by_id global_tbl (ib_id b) with
            | Some gid, Some gnm =>
                if Z.eqb gid (ib_id b) && name_eqb gnm (ib_name b) then
                  check_tu_id_agreement err_ctor global_tbl tl
                else
                  VErr (err_ctor (ib_id b))
            | _, _ => VErr (err_ctor (ib_id b))
            end
      end
  end.

Fixpoint check_tu_id_tables (err_ctor : Z -> bridge_error)
  (global_tbl : list id_binding) (tu_tbls : list (list id_binding))
  (tus : list tu_unit) : validation_result unit :=
  match tu_tbls, tus with
  | nil, nil => VOk tt
  | tbl :: tbls', _ :: tus' =>
      vbind (check_id_bijection err_ctor tbl) (fun _ =>
      vbind (check_tu_id_agreement err_ctor global_tbl tbl) (fun _ =>
        check_tu_id_tables err_ctor global_tbl tbls' tus'))
  | _, _ => VErr (err_ctor 0)
  end.

Definition check_id_in_table (err_ctor : Z -> bridge_error)
  (tbl : list id_binding) (id : Z) : validation_result unit :=
  match lookup_name_by_id tbl id with
  | Some _ => VOk tt
  | None => VErr (err_ctor id)
  end.

Fixpoint check_ids_in_table (err_ctor : Z -> bridge_error)
  (tbl : list id_binding) (ids : list Z) : validation_result unit :=
  match ids with
  | nil => VOk tt
  | id :: tl =>
      vbind (check_id_in_table err_ctor tbl id) (fun _ =>
        check_ids_in_table err_ctor tbl tl)
  end.

Definition check_tu_unit_ids_covered (global_syms global_comps : list id_binding)
  (u : tu_unit) : validation_result unit :=
  vbind (check_ids_in_table CrossTuInterfaceMismatch global_syms
           (map ss_id (tu_exports u))) (fun _ =>
  vbind (check_ids_in_table CrossTuInterfaceMismatch global_syms
           (map ss_id (tu_imports u))) (fun _ =>
  vbind (check_ids_in_table CrossTuInterfaceMismatch global_syms
           (map cf_id (cp_functions (tu_cil u)))) (fun _ =>
  vbind (check_ids_in_table CrossTuInterfaceMismatch global_syms
           (map kf_id (kp_functions (tu_clight u)))) (fun _ =>
  vbind (check_ids_in_table CrossTuInterfaceMismatch global_syms
           (map gv_id (cp_globals (tu_cil u)))) (fun _ =>
  vbind (check_ids_in_table CrossTuInterfaceMismatch global_syms
           (map gv_id (kp_globals (tu_clight u)))) (fun _ =>
  vbind (check_id_in_table CrossTuInterfaceMismatch global_syms
           (cp_main (tu_cil u))) (fun _ =>
  vbind (check_id_in_table CrossTuInterfaceMismatch global_syms
           (kp_main (tu_clight u))) (fun _ =>
  vbind (check_ids_in_table CrossTuCompositeMismatch global_comps
           (map cd_id (cp_composites (tu_cil u)))) (fun _ =>
    check_ids_in_table CrossTuCompositeMismatch global_comps
      (map cd_id (kp_composites (tu_clight u)))))))))))).

Fixpoint check_tu_ids_covered (global_syms global_comps : list id_binding)
  (tus : list tu_unit) : validation_result unit :=
  match tus with
  | nil => VOk tt
  | u :: tl =>
      vbind (check_tu_unit_ids_covered global_syms global_comps u) (fun _ =>
        check_tu_ids_covered global_syms global_comps tl)
  end.

(* ========================================================================= *)
(* 3. Verified Typed Extern-Spec Table                                       *)
(* ========================================================================= *)

Inductive extern_effect_class : Type :=
  | ExtIoPure
  | ExtPure
  | ExtReadOnlyMem
  | ExtBoundedWriteDst.

Record extern_spec_entry : Type := mk_extern_spec {
  es_name : list Z;
  es_sig : sym_sig;
  es_effect : extern_effect_class;
  es_audited : bool
}.

Fixpoint extern_pointee_type_ok (t : btype) : bool :=
  match t with
  | BTvoid => true
  | BTint _ _ _ => true
  | BTlong _ _ => true
  | BTfloat _ _ => true
  | BTpointer p _ => extern_pointee_type_ok p
  | BTarray e n _ => Z.geb n 0 && extern_pointee_type_ok e
  | BTstruct cid _ => Z.gtb cid 0
  | BTunion cid _ => Z.gtb cid 0
  | BTfunction _ _ => false
  end.

Definition extern_arg_type_ok (t : btype) : bool :=
  match t with
  | BTint _ _ false => true
  | BTlong _ false => true
  | BTfloat _ false => true
  | BTpointer p false => extern_pointee_type_ok p
  | _ => false
  end.

Definition extern_ret_type_ok (t : btype) : bool :=
  match t with
  | BTvoid => true
  | _ => extern_arg_type_ok t
  end.

Definition extern_fn_type_ok (t : btype) : bool :=
  match t with
  | BTfunction args res =>
      forallb extern_arg_type_ok args && extern_ret_type_ok res
  | _ => false
  end.

Fixpoint lookup_extern_spec (specs : list extern_spec_entry) (sid : Z)
  : option extern_spec_entry :=
  match specs with
  | nil => None
  | e :: tl =>
      if Z.eqb (ss_id (es_sig e)) sid then Some e
      else lookup_extern_spec tl sid
  end.

Definition check_extern_spec_entry (global_syms : list id_binding)
  (e : extern_spec_entry) : validation_result unit :=
  let s := es_sig e in
  if negb (es_audited e) then
    VErr (UnresolvedExtern (ss_id s))
  else
    match es_name e with
    | nil => VErr (CrossTuInterfaceMismatch (ss_id s))
    | _ :: _ =>
        if negb (Z.gtb (ss_id s) 0) then
          VErr (CrossTuInterfaceMismatch (ss_id s))
        else if negb (ss_is_func s && negb (ss_readonly s) &&
                      negb (ss_volatile s) && extern_fn_type_ok (ss_type s)) then
          VErr (CrossTuInterfaceMismatch (ss_id s))
        else
          match lookup_id_by_name global_syms (es_name e),
                lookup_name_by_id global_syms (ss_id s) with
          | Some gid, Some gnm =>
              if Z.eqb gid (ss_id s) && name_eqb gnm (es_name e) then
                VOk tt
              else
                VErr (CrossTuInterfaceMismatch (ss_id s))
          | _, _ => VErr (CrossTuInterfaceMismatch (ss_id s))
          end
    end.

Fixpoint check_extern_spec_entries (global_syms : list id_binding)
  (specs : list extern_spec_entry) : validation_result unit :=
  match specs with
  | nil => VOk tt
  | e :: tl =>
      vbind (check_extern_spec_entry global_syms e) (fun _ =>
        match lookup_extern_spec tl (ss_id (es_sig e)) with
        | Some _ => VErr (DuplicateStrongSymbol (ss_id (es_sig e)))
        | None => check_extern_spec_entries global_syms tl
        end)
  end.

Definition validate_extern_spec_table (global_syms : list id_binding)
  (specs : list extern_spec_entry) : validation_result (list sym_sig) :=
  vbind (check_extern_spec_entries global_syms specs)
    (fun _ => VOk (map es_sig specs)).

(* ========================================================================= *)
(* 4. Soundness & Bijection Proofs (all Closed under the global context)     *)
(* ========================================================================= *)

Lemma lookup_id_by_name_in : forall tbl nm id,
  lookup_id_by_name tbl nm = Some id -> In (mk_id_binding nm id) tbl.
Proof.
  induction tbl as [|b tl IH]; intros nm id H; simpl in H; [discriminate|].
  destruct (name_eqb (ib_name b) nm) eqn:E.
  - inversion H; subst. apply name_eqb_eq in E.
    destruct b as [bn bi]; simpl in *. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma lookup_name_by_id_in : forall tbl id nm,
  lookup_name_by_id tbl id = Some nm -> In (mk_id_binding nm id) tbl.
Proof.
  induction tbl as [|b tl IH]; intros id nm H; simpl in H; [discriminate|].
  destruct (Z.eqb (ib_id b) id) eqn:E.
  - inversion H; subst. apply Z.eqb_eq in E.
    destruct b as [bn bi]; simpl in *. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma in_lookup_id_by_name : forall tbl b,
  In b tbl -> exists id', lookup_id_by_name tbl (ib_name b) = Some id'.
Proof.
  induction tbl as [|hd tl IH]; intros b Hin; simpl in Hin; [contradiction|].
  simpl. destruct (name_eqb (ib_name hd) (ib_name b)) eqn:E.
  - exists (ib_id hd). reflexivity.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite name_eqb_refl in E. discriminate.
    + apply IH. exact Htl.
Qed.

Lemma in_lookup_name_by_id : forall tbl b,
  In b tbl -> exists nm', lookup_name_by_id tbl (ib_id b) = Some nm'.
Proof.
  induction tbl as [|hd tl IH]; intros b Hin; simpl in Hin; [contradiction|].
  simpl. destruct (Z.eqb (ib_id hd) (ib_id b)) eqn:E.
  - exists (ib_name hd). reflexivity.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite Z.eqb_refl in E. discriminate.
    + apply IH. exact Htl.
Qed.

Lemma check_id_bijection_wf : forall err_ctor tbl e,
  check_id_bijection err_ctor tbl = VOk tt ->
  In e tbl ->
  ib_name e <> nil /\ ib_id e > 0.
Proof.
  induction tbl as [|hd tl IH]; intros e Hchk Hin; [inversion Hin|].
  simpl in Hchk.
  destruct (ib_name hd) as [|c cs] eqn:Enm; [discriminate|].
  destruct (Z.gtb (ib_id hd) 0) eqn:Hpos; [|discriminate].
  destruct (lookup_id_by_name tl (c :: cs)); [discriminate|].
  destruct (lookup_name_by_id tl (ib_id hd)); [discriminate|].
  destruct Hin as [Heq | Htl].
  - subst. split; [rewrite Enm; discriminate | apply Z.gtb_lt in Hpos; lia].
  - apply IH; assumption.
Qed.

Theorem check_id_bijection_injective : forall err_ctor tbl e1 e2,
  check_id_bijection err_ctor tbl = VOk tt ->
  In e1 tbl -> In e2 tbl ->
  ib_id e1 = ib_id e2 ->
  ib_name e1 = ib_name e2.
Proof.
  induction tbl as [|hd tl IH]; intros e1 e2 Hchk Hin1 Hin2 Hid; [inversion Hin1|].
  simpl in Hchk.
  destruct (ib_name hd) as [|c cs] eqn:Enm; [discriminate|].
  destruct (Z.gtb (ib_id hd) 0) eqn:Hpos; [|discriminate].
  destruct (lookup_id_by_name tl (c :: cs)) eqn:Hl1; [discriminate|].
  destruct (lookup_name_by_id tl (ib_id hd)) eqn:Hl2; [discriminate|].
  destruct Hin1 as [E1 | H1]; destruct Hin2 as [E2 | H2]; subst.
  - reflexivity.
  - destruct (in_lookup_name_by_id tl e2 H2) as [nm' Hlu].
    rewrite <- Hid in Hlu. rewrite Hl2 in Hlu. discriminate.
  - destruct (in_lookup_name_by_id tl e1 H1) as [nm' Hlu].
    rewrite Hid in Hlu. rewrite Hl2 in Hlu. discriminate.
  - eapply IH; eassumption.
Qed.

Theorem check_id_bijection_functional : forall err_ctor tbl e1 e2,
  check_id_bijection err_ctor tbl = VOk tt ->
  In e1 tbl -> In e2 tbl ->
  ib_name e1 = ib_name e2 ->
  ib_id e1 = ib_id e2.
Proof.
  induction tbl as [|hd tl IH]; intros e1 e2 Hchk Hin1 Hin2 Hnm; [inversion Hin1|].
  simpl in Hchk.
  destruct (ib_name hd) as [|c cs] eqn:Enm; [discriminate|].
  destruct (Z.gtb (ib_id hd) 0) eqn:Hpos; [|discriminate].
  destruct (lookup_id_by_name tl (c :: cs)) eqn:Hl1; [discriminate|].
  destruct (lookup_name_by_id tl (ib_id hd)) eqn:Hl2; [discriminate|].
  destruct Hin1 as [E1 | H1]; destruct Hin2 as [E2 | H2]; subst.
  - reflexivity.
  - destruct (in_lookup_id_by_name tl e2 H2) as [id' Hlu].
    rewrite <- Hnm, Enm in Hlu. rewrite Hl1 in Hlu. discriminate.
  - destruct (in_lookup_id_by_name tl e1 H1) as [id' Hlu].
    rewrite Hnm, Enm in Hlu. rewrite Hl1 in Hlu. discriminate.
  - eapply IH; eassumption.
Qed.

Lemma check_tu_id_agreement_in : forall err_ctor global_tbl tu_tbl b,
  check_tu_id_agreement err_ctor global_tbl tu_tbl = VOk tt ->
  In b tu_tbl ->
  In b global_tbl.
Proof.
  induction tu_tbl as [|hd tl IH]; intros b Hchk Hin; [inversion Hin|].
  simpl in Hchk.
  destruct (ib_name hd) as [|c cs] eqn:Enm; [discriminate|].
  destruct (Z.gtb (ib_id hd) 0); [|discriminate].
  destruct (lookup_id_by_name global_tbl (c :: cs)) as [gid|] eqn:Hl1; [|discriminate].
  destruct (lookup_name_by_id global_tbl (ib_id hd)) as [gnm|] eqn:Hl2; [|discriminate].
  destruct (Z.eqb gid (ib_id hd) && name_eqb gnm (c :: cs)) eqn:Eeq; [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst b. apply andb_true_iff in Eeq. destruct Eeq as [Hgid _].
    apply Z.eqb_eq in Hgid. subst gid.
    apply lookup_id_by_name_in in Hl1.
    destruct hd as [hn hi]; simpl in *. subst hn. exact Hl1.
  - apply IH; assumption.
Qed.

Theorem check_tu_id_agreement_sound :
  forall err_ctor global_tbl tu_tbl1 tu_tbl2,
  check_id_bijection err_ctor global_tbl = VOk tt ->
  check_tu_id_agreement err_ctor global_tbl tu_tbl1 = VOk tt ->
  check_tu_id_agreement err_ctor global_tbl tu_tbl2 = VOk tt ->
  (forall b, In b tu_tbl1 -> In b global_tbl) /\
  (forall b, In b tu_tbl2 -> In b global_tbl) /\
  (forall b1 b2, In b1 tu_tbl1 -> In b2 tu_tbl2 ->
     ib_name b1 = ib_name b2 <-> ib_id b1 = ib_id b2).
Proof.
  intros err_ctor global_tbl tu_tbl1 tu_tbl2 Hbij Hag1 Hag2.
  split; [intros b Hb; eapply check_tu_id_agreement_in; [exact Hag1 | exact Hb]|].
  split; [intros b Hb; eapply check_tu_id_agreement_in; [exact Hag2 | exact Hb]|].
  intros b1 b2 Hb1 Hb2.
  pose proof (check_tu_id_agreement_in err_ctor global_tbl tu_tbl1 b1 Hag1 Hb1) as Hg1.
  pose proof (check_tu_id_agreement_in err_ctor global_tbl tu_tbl2 b2 Hag2 Hb2) as Hg2.
  split; intro H.
  - eapply check_id_bijection_functional; [exact Hbij | exact Hg1 | exact Hg2 | exact H].
  - eapply check_id_bijection_injective; [exact Hbij | exact Hg1 | exact Hg2 | exact H].
Qed.

Lemma check_tu_id_tables_in : forall err_ctor global_tbl tu_tbls tus tbl,
  check_tu_id_tables err_ctor global_tbl tu_tbls tus = VOk tt ->
  In tbl tu_tbls ->
  check_id_bijection err_ctor tbl = VOk tt /\
  check_tu_id_agreement err_ctor global_tbl tbl = VOk tt.
Proof.
  induction tu_tbls as [|hd tl IH]; intros tus tbl Hchk Hin; [inversion Hin|].
  destruct tus as [|u tus']; [simpl in Hchk; discriminate|].
  simpl in Hchk. unfold vbind in Hchk.
  destruct (check_id_bijection err_ctor hd) as [[]|] eqn:Eb; [|discriminate].
  destruct (check_tu_id_agreement err_ctor global_tbl hd) as [[]|] eqn:Ea; [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst. split; assumption.
  - eapply IH; eassumption.
Qed.

Lemma check_id_in_table_ex : forall err_ctor tbl id,
  check_id_in_table err_ctor tbl id = VOk tt ->
  exists nm, In (mk_id_binding nm id) tbl.
Proof.
  intros err_ctor tbl id H. unfold check_id_in_table in H.
  destruct (lookup_name_by_id tbl id) as [nm|] eqn:E; [|discriminate].
  exists nm. apply lookup_name_by_id_in. exact E.
Qed.

Lemma check_ids_in_table_ex : forall err_ctor tbl ids id,
  check_ids_in_table err_ctor tbl ids = VOk tt ->
  In id ids ->
  exists nm, In (mk_id_binding nm id) tbl.
Proof.
  induction ids as [|hd tl IH]; intros id Hchk Hin; [inversion Hin|].
  simpl in Hchk. unfold vbind in Hchk.
  destruct (check_id_in_table err_ctor tbl hd) as [[]|] eqn:Eh; [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst. eapply check_id_in_table_ex; exact Eh.
  - apply IH; assumption.
Qed.

Theorem check_tu_ids_covered_sound : forall global_syms global_comps tus u,
  check_tu_ids_covered global_syms global_comps tus = VOk tt ->
  In u tus ->
  (forall s, In s (tu_exports u) -> exists nm, In (mk_id_binding nm (ss_id s)) global_syms) /\
  (forall s, In s (tu_imports u) -> exists nm, In (mk_id_binding nm (ss_id s)) global_syms) /\
  (forall f, In f (cp_functions (tu_cil u)) -> exists nm, In (mk_id_binding nm (cf_id f)) global_syms) /\
  (forall f, In f (kp_functions (tu_clight u)) -> exists nm, In (mk_id_binding nm (kf_id f)) global_syms) /\
  (forall g, In g (cp_globals (tu_cil u)) -> exists nm, In (mk_id_binding nm (gv_id g)) global_syms) /\
  (forall g, In g (kp_globals (tu_clight u)) -> exists nm, In (mk_id_binding nm (gv_id g)) global_syms) /\
  (exists nm, In (mk_id_binding nm (cp_main (tu_cil u))) global_syms) /\
  (exists nm, In (mk_id_binding nm (kp_main (tu_clight u))) global_syms) /\
  (forall c, In c (cp_composites (tu_cil u)) -> exists nm, In (mk_id_binding nm (cd_id c)) global_comps) /\
  (forall c, In c (kp_composites (tu_clight u)) -> exists nm, In (mk_id_binding nm (cd_id c)) global_comps).
Proof.
  induction tus as [|hd tl IH]; intros u Hchk Hin; [inversion Hin|].
  simpl in Hchk. unfold vbind in Hchk.
  destruct (check_tu_unit_ids_covered global_syms global_comps hd) as [[]|] eqn:Ehd;
    [|discriminate].
  destruct Hin as [Heq | Htl]; [|apply IH; assumption].
  subst hd. unfold check_tu_unit_ids_covered, vbind in Ehd.
  repeat match type of Ehd with
  | match ?x with VOk _ => _ | VErr _ => _ end = VOk tt =>
      let H := fresh "H" in
      destruct x as [[]|] eqn:H; [|discriminate]
  end.
  repeat split.
  - intros s Hs. eapply check_ids_in_table_ex; [exact H | apply in_map; exact Hs].
  - intros s Hs. eapply check_ids_in_table_ex; [exact H0 | apply in_map; exact Hs].
  - intros f Hf. eapply check_ids_in_table_ex; [exact H1 | apply in_map; exact Hf].
  - intros f Hf. eapply check_ids_in_table_ex; [exact H2 | apply in_map; exact Hf].
  - intros g Hg. eapply check_ids_in_table_ex; [exact H3 | apply in_map; exact Hg].
  - intros g Hg. eapply check_ids_in_table_ex; [exact H4 | apply in_map; exact Hg].
  - eapply check_id_in_table_ex; exact H5.
  - eapply check_id_in_table_ex; exact H6.
  - intros c Hc. eapply check_ids_in_table_ex; [exact H7 | apply in_map; exact Hc].
  - intros c Hc. eapply check_ids_in_table_ex; [exact Ehd | apply in_map; exact Hc].
Qed.

Lemma in_lookup_extern_spec : forall specs e,
  In e specs -> exists e', lookup_extern_spec specs (ss_id (es_sig e)) = Some e'.
Proof.
  induction specs as [|hd tl IH]; intros e Hin; [inversion Hin|].
  simpl. destruct (Z.eqb (ss_id (es_sig hd)) (ss_id (es_sig e))) eqn:E.
  - exists hd. reflexivity.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite Z.eqb_refl in E. discriminate.
    + apply IH. exact Htl.
Qed.

Lemma check_extern_spec_entry_ok : forall global_syms e,
  check_extern_spec_entry global_syms e = VOk tt ->
  es_audited e = true /\
  es_name e <> nil /\
  ss_id (es_sig e) > 0 /\
  ss_is_func (es_sig e) = true /\
  ss_readonly (es_sig e) = false /\
  ss_volatile (es_sig e) = false /\
  extern_fn_type_ok (ss_type (es_sig e)) = true /\
  In (mk_id_binding (es_name e) (ss_id (es_sig e))) global_syms.
Proof.
  intros global_syms e H. unfold check_extern_spec_entry in H.
  destruct (es_audited e) eqn:Haud; [|discriminate].
  destruct (es_name e) as [|c cs] eqn:Enm; [discriminate|].
  destruct (Z.gtb (ss_id (es_sig e)) 0) eqn:Hpos; [|discriminate].
  destruct (ss_is_func (es_sig e) && negb (ss_readonly (es_sig e)) &&
            negb (ss_volatile (es_sig e)) && extern_fn_type_ok (ss_type (es_sig e))) eqn:Hty;
    [|discriminate].
  destruct (lookup_id_by_name global_syms (c :: cs)) as [gid|] eqn:Hl1; [|discriminate].
  destruct (lookup_name_by_id global_syms (ss_id (es_sig e))) as [gnm|] eqn:Hl2; [|discriminate].
  destruct (Z.eqb gid (ss_id (es_sig e)) && name_eqb gnm (c :: cs)) eqn:Eeq; [|discriminate].
  apply andb_true_iff in Eeq. destruct Eeq as [Hgid Hgnm].
  apply Z.eqb_eq in Hgid. subst gid.
  apply andb_true_iff in Hty. destruct Hty as [Hty1 Hfnok].
  apply andb_true_iff in Hty1. destruct Hty1 as [Hty2 Hvol].
  apply andb_true_iff in Hty2. destruct Hty2 as [Hisfn Hro].
  apply negb_true_iff in Hvol. apply negb_true_iff in Hro.
  apply Z.gtb_lt in Hpos.
  apply lookup_id_by_name_in in Hl1.
  repeat split; try assumption; try lia; discriminate.
Qed.

Lemma check_extern_spec_entries_in : forall global_syms specs e,
  check_extern_spec_entries global_syms specs = VOk tt ->
  In e specs ->
  check_extern_spec_entry global_syms e = VOk tt.
Proof.
  induction specs as [|hd tl IH]; intros e Hchk Hin; [inversion Hin|].
  simpl in Hchk. unfold vbind in Hchk.
  destruct (check_extern_spec_entry global_syms hd) as [[]|] eqn:Ehd; [|discriminate].
  destruct (lookup_extern_spec tl (ss_id (es_sig hd))); [discriminate|].
  destruct Hin as [Heq | Htl]; [subst; exact Ehd | apply IH; assumption].
Qed.

Lemma check_extern_spec_entries_unique : forall global_syms specs e1 e2,
  check_extern_spec_entries global_syms specs = VOk tt ->
  In e1 specs -> In e2 specs ->
  ss_id (es_sig e1) = ss_id (es_sig e2) ->
  e1 = e2.
Proof.
  induction specs as [|hd tl IH]; intros e1 e2 Hchk Hin1 Hin2 Hid; [inversion Hin1|].
  simpl in Hchk. unfold vbind in Hchk.
  destruct (check_extern_spec_entry global_syms hd) as [[]|]; [|discriminate].
  destruct (lookup_extern_spec tl (ss_id (es_sig hd))) eqn:Hlu; [discriminate|].
  destruct Hin1 as [E1 | H1]; destruct Hin2 as [E2 | H2]; subst.
  - reflexivity.
  - destruct (in_lookup_extern_spec tl e2 H2) as [e' Hlu'].
    rewrite <- Hid in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - destruct (in_lookup_extern_spec tl e1 H1) as [e' Hlu'].
    rewrite Hid in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - eapply IH; eassumption.
Qed.

Theorem validate_extern_spec_table_sound : forall global_syms specs wl,
  validate_extern_spec_table global_syms specs = VOk wl ->
  wl = map es_sig specs /\
  (forall e, In e specs ->
     es_audited e = true /\
     es_name e <> nil /\
     ss_id (es_sig e) > 0 /\
     ss_is_func (es_sig e) = true /\
     ss_readonly (es_sig e) = false /\
     ss_volatile (es_sig e) = false /\
     extern_fn_type_ok (ss_type (es_sig e)) = true /\
     In (mk_id_binding (es_name e) (ss_id (es_sig e))) global_syms) /\
  (forall e1 e2, In e1 specs -> In e2 specs ->
     ss_id (es_sig e1) = ss_id (es_sig e2) -> e1 = e2).
Proof.
  intros global_syms specs wl H. unfold validate_extern_spec_table, vbind in H.
  destruct (check_extern_spec_entries global_syms specs) as [[]|] eqn:Hchk; [|discriminate].
  inversion H; subst wl.
  split; [reflexivity|].
  split.
  - intros e Hin. apply check_extern_spec_entry_ok.
    eapply check_extern_spec_entries_in; eassumption.
  - intros e1 e2 Hin1 Hin2 Hid.
    eapply check_extern_spec_entries_unique; eassumption.
Qed.

(* ========================================================================= *)
(* 5. Stage 48 Audited Non-Variadic C99 Libc Extern Catalogue (54 entries)   *)
(* ========================================================================= *)

Definition extern_effect_class_eqb (c1 c2 : extern_effect_class) : bool :=
  match c1, c2 with
  | ExtIoPure, ExtIoPure => true
  | ExtPure, ExtPure => true
  | ExtReadOnlyMem, ExtReadOnlyMem => true
  | ExtBoundedWriteDst, ExtBoundedWriteDst => true
  | _, _ => false
  end.

Theorem extern_effect_class_eqb_eq : forall c1 c2,
  extern_effect_class_eqb c1 c2 = true <-> c1 = c2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; discriminate.
Qed.

Record audited_libc_template : Type := mk_audited_libc_template {
  alt_name : list Z;
  alt_type : btype;
  alt_effect : extern_effect_class
}.

(* Canonical Stage 48 audited C99 non-variadic libc extern catalogue:
   - Strictly excludes all variadic functions (printf, snprintf, sprintf,
     scanf, fprintf, etc.), long double / __int128 signatures, and OS/shell
     calls (system, popen, exec*, etc.).
   - Parameterized by target pointer width (ptr64), char signedness, and the
     composite ID for FILE (file_cid > 0 uses struct FILE pointer; <= 0 uses void pointer). *)
Definition stage48_audited_libc_catalogue
  (ptr64 char_signed : bool) (file_cid : Z) : list audited_libc_template :=
  let t_i32s := BTint BI32 BSigned false in
  let t_long_s := if ptr64 then BTlong BSigned false else t_i32s in
  let t_long_u := if ptr64 then BTlong BUnsigned false else BTint BI32 BUnsigned false in
  let t_llong_s := BTlong BSigned false in
  let t_size := t_long_u in
  let t_char := BTint BI8 (if char_signed then BSigned else BUnsigned) false in
  let t_void_p := BTpointer BTvoid false in
  let t_char_p := BTpointer t_char false in
  let t_char_pp := BTpointer t_char_p false in
  let t_f32 := BTfloat BF32 false in
  let t_f64 := BTfloat BF64 false in
  let t_file_p :=
    if Z.gtb file_cid 0 then BTpointer (BTstruct file_cid false) false else t_void_p in
  [ (* Original 11 audited libc externs *)
    mk_audited_libc_template [112; 117; 116; 99; 104; 97; 114] (BTfunction [t_i32s] t_i32s) ExtIoPure; (* putchar *)
    mk_audited_libc_template [97; 98; 115] (BTfunction [t_i32s] t_i32s) ExtPure; (* abs *)
    mk_audited_libc_template [108; 97; 98; 115] (BTfunction [t_long_s] t_long_s) ExtPure; (* labs *)
    mk_audited_libc_template [109; 101; 109; 99; 109; 112] (BTfunction [t_void_p; t_void_p; t_size] t_i32s) ExtReadOnlyMem; (* memcmp *)
    mk_audited_libc_template [115; 116; 114; 99; 109; 112] (BTfunction [t_char_p; t_char_p] t_i32s) ExtReadOnlyMem; (* strcmp *)
    mk_audited_libc_template [115; 116; 114; 110; 99; 109; 112] (BTfunction [t_char_p; t_char_p; t_size] t_i32s) ExtReadOnlyMem; (* strncmp *)
    mk_audited_libc_template [115; 116; 114; 108; 101; 110] (BTfunction [t_char_p] t_size) ExtReadOnlyMem; (* strlen *)
    mk_audited_libc_template [115; 116; 114; 110; 108; 101; 110] (BTfunction [t_char_p; t_size] t_size) ExtReadOnlyMem; (* strnlen *)
    mk_audited_libc_template [109; 101; 109; 99; 112; 121] (BTfunction [t_void_p; t_void_p; t_size] t_void_p) ExtBoundedWriteDst; (* memcpy *)
    mk_audited_libc_template [109; 101; 109; 109; 111; 118; 101] (BTfunction [t_void_p; t_void_p; t_size] t_void_p) ExtBoundedWriteDst; (* memmove *)
    mk_audited_libc_template [109; 101; 109; 115; 101; 116] (BTfunction [t_void_p; t_i32s; t_size] t_void_p) ExtBoundedWriteDst; (* memset *)
    (* Tier A ExtPure additions (21 non-variadic stdlib/math/ctype functions) *)
    mk_audited_libc_template [108; 108; 97; 98; 115] (BTfunction [t_llong_s] t_llong_s) ExtPure; (* llabs *)
    mk_audited_libc_template [102; 97; 98; 115] (BTfunction [t_f64] t_f64) ExtPure; (* fabs *)
    mk_audited_libc_template [102; 97; 98; 115; 102] (BTfunction [t_f32] t_f32) ExtPure; (* fabsf *)
    mk_audited_libc_template [115; 113; 114; 116] (BTfunction [t_f64] t_f64) ExtPure; (* sqrt *)
    mk_audited_libc_template [115; 113; 114; 116; 102] (BTfunction [t_f32] t_f32) ExtPure; (* sqrtf *)
    mk_audited_libc_template [101; 120; 112] (BTfunction [t_f64] t_f64) ExtPure; (* exp *)
    mk_audited_libc_template [112; 111; 119] (BTfunction [t_f64; t_f64] t_f64) ExtPure; (* pow *)
    mk_audited_libc_template [108; 100; 101; 120; 112] (BTfunction [t_f64; t_i32s] t_f64) ExtPure; (* ldexp *)
    mk_audited_libc_template [102; 108; 111; 111; 114] (BTfunction [t_f64] t_f64) ExtPure; (* floor *)
    mk_audited_libc_template [99; 101; 105; 108] (BTfunction [t_f64] t_f64) ExtPure; (* ceil *)
    mk_audited_libc_template [114; 105; 110; 116] (BTfunction [t_f64] t_f64) ExtPure; (* rint *)
    mk_audited_libc_template [99; 111; 112; 121; 115; 105; 103; 110] (BTfunction [t_f64; t_f64] t_f64) ExtPure; (* copysign *)
    mk_audited_libc_template [115; 99; 97; 108; 98; 110] (BTfunction [t_f64; t_i32s] t_f64) ExtPure; (* scalbn *)
    mk_audited_libc_template [115; 105; 110] (BTfunction [t_f64] t_f64) ExtPure; (* sin *)
    mk_audited_libc_template [99; 111; 115] (BTfunction [t_f64] t_f64) ExtPure; (* cos *)
    mk_audited_libc_template [108; 111; 103] (BTfunction [t_f64] t_f64) ExtPure; (* log *)
    mk_audited_libc_template [97; 116; 97; 110; 50] (BTfunction [t_f64; t_f64] t_f64) ExtPure; (* atan2 *)
    mk_audited_libc_template [102; 109; 111; 100] (BTfunction [t_f64; t_f64] t_f64) ExtPure; (* fmod *)
    mk_audited_libc_template [99; 98; 114; 116; 102] (BTfunction [t_f32] t_f32) ExtPure; (* cbrtf *)
    mk_audited_libc_template [116; 111; 108; 111; 119; 101; 114] (BTfunction [t_i32s] t_i32s) ExtPure; (* tolower *)
    mk_audited_libc_template [116; 111; 117; 112; 112; 101; 114] (BTfunction [t_i32s] t_i32s) ExtPure; (* toupper *)
    (* Tier A ExtReadOnlyMem additions (7 non-variadic string/memory readers) *)
    mk_audited_libc_template [115; 116; 114; 99; 104; 114] (BTfunction [t_char_p; t_i32s] t_char_p) ExtReadOnlyMem; (* strchr *)
    mk_audited_libc_template [115; 116; 114; 114; 99; 104; 114] (BTfunction [t_char_p; t_i32s] t_char_p) ExtReadOnlyMem; (* strrchr *)
    mk_audited_libc_template [115; 116; 114; 115; 116; 114] (BTfunction [t_char_p; t_char_p] t_char_p) ExtReadOnlyMem; (* strstr *)
    mk_audited_libc_template [97; 116; 111; 105] (BTfunction [t_char_p] t_i32s) ExtReadOnlyMem; (* atoi *)
    mk_audited_libc_template [115; 116; 114; 116; 111; 108] (BTfunction [t_char_p; t_char_pp; t_i32s] t_long_s) ExtReadOnlyMem; (* strtol *)
    mk_audited_libc_template [115; 116; 114; 116; 111; 117; 108] (BTfunction [t_char_p; t_char_pp; t_i32s] t_long_u) ExtReadOnlyMem; (* strtoul *)
    mk_audited_libc_template [109; 101; 109; 99; 104; 114] (BTfunction [t_void_p; t_i32s; t_size] t_void_p) ExtReadOnlyMem; (* memchr *)
    (* Tier A ExtBoundedWriteDst additions (9 non-variadic buffer/allocator/read functions) *)
    mk_audited_libc_template [115; 116; 114; 99; 112; 121] (BTfunction [t_char_p; t_char_p] t_char_p) ExtBoundedWriteDst; (* strcpy *)
    mk_audited_libc_template [115; 116; 114; 110; 99; 112; 121] (BTfunction [t_char_p; t_char_p; t_size] t_char_p) ExtBoundedWriteDst; (* strncpy *)
    mk_audited_libc_template [115; 116; 114; 99; 97; 116] (BTfunction [t_char_p; t_char_p] t_char_p) ExtBoundedWriteDst; (* strcat *)
    mk_audited_libc_template [115; 116; 114; 110; 99; 97; 116] (BTfunction [t_char_p; t_char_p; t_size] t_char_p) ExtBoundedWriteDst; (* strncat *)
    mk_audited_libc_template [109; 97; 108; 108; 111; 99] (BTfunction [t_size] t_void_p) ExtBoundedWriteDst; (* malloc *)
    mk_audited_libc_template [99; 97; 108; 108; 111; 99] (BTfunction [t_size; t_size] t_void_p) ExtBoundedWriteDst; (* calloc *)
    mk_audited_libc_template [114; 101; 97; 108; 108; 111; 99] (BTfunction [t_void_p; t_size] t_void_p) ExtBoundedWriteDst; (* realloc *)
    mk_audited_libc_template [102; 114; 101; 101] (BTfunction [t_void_p] BTvoid) ExtBoundedWriteDst; (* free *)
    mk_audited_libc_template [102; 114; 101; 97; 100] (BTfunction [t_void_p; t_size; t_size; t_file_p] t_size) ExtBoundedWriteDst; (* fread *)
    (* Tier A ExtIoPure additions (6 non-variadic stdio/termination functions) *)
    mk_audited_libc_template [101; 120; 105; 116] (BTfunction [t_i32s] BTvoid) ExtIoPure; (* exit *)
    mk_audited_libc_template [97; 98; 111; 114; 116] (BTfunction nil BTvoid) ExtIoPure; (* abort *)
    mk_audited_libc_template [102; 112; 117; 116; 115] (BTfunction [t_char_p; t_file_p] t_i32s) ExtIoPure; (* fputs *)
    mk_audited_libc_template [102; 119; 114; 105; 116; 101] (BTfunction [t_void_p; t_size; t_size; t_file_p] t_size) ExtIoPure; (* fwrite *)
    mk_audited_libc_template [102; 102; 108; 117; 115; 104] (BTfunction [t_file_p] t_i32s) ExtIoPure; (* fflush *)
    mk_audited_libc_template [112; 117; 116; 115] (BTfunction [t_char_p] t_i32s) ExtIoPure (* puts *)
  ].

Fixpoint lookup_audited_template_list
  (ts : list audited_libc_template) (nm : list Z) : option audited_libc_template :=
  match ts with
  | nil => None
  | t :: tl =>
      if name_eqb (alt_name t) nm then Some t
      else lookup_audited_template_list tl nm
  end.

Definition lookup_audited_libc_template
  (ptr64 char_signed : bool) (file_cid : Z) (nm : list Z) : option audited_libc_template :=
  lookup_audited_template_list (stage48_audited_libc_catalogue ptr64 char_signed file_cid) nm.

Definition check_extern_spec_in_catalogue
  (ptr64 char_signed : bool) (file_cid : Z)
  (e : extern_spec_entry) : validation_result unit :=
  match lookup_audited_libc_template ptr64 char_signed file_cid (es_name e) with
  | None => VErr (UnresolvedExtern (ss_id (es_sig e)))
  | Some tpl =>
      if btype_eqb (ss_type (es_sig e)) (alt_type tpl) &&
         extern_effect_class_eqb (es_effect e) (alt_effect tpl) then
        VOk tt
      else
        VErr (CrossTuInterfaceMismatch (ss_id (es_sig e)))
  end.

Fixpoint check_extern_specs_in_catalogue
  (ptr64 char_signed : bool) (file_cid : Z)
  (specs : list extern_spec_entry) : validation_result unit :=
  match specs with
  | nil => VOk tt
  | e :: tl =>
      vbind (check_extern_spec_in_catalogue ptr64 char_signed file_cid e) (fun _ =>
        check_extern_specs_in_catalogue ptr64 char_signed file_cid tl)
  end.

Definition validate_extern_spec_table_audited
  (ptr64 char_signed : bool) (file_cid : Z)
  (global_syms : list id_binding) (specs : list extern_spec_entry)
  : validation_result (list sym_sig) :=
  vbind (validate_extern_spec_table global_syms specs) (fun wl =>
    vbind (check_extern_specs_in_catalogue ptr64 char_signed file_cid specs)
      (fun _ => VOk wl)).

Definition audited_template_wf (t : audited_libc_template) : bool :=
  match alt_name t with
  | nil => false
  | _ :: _ => extern_fn_type_ok (alt_type t)
  end.

Fixpoint no_dup_template_names (ts : list audited_libc_template) : bool :=
  match ts with
  | nil => true
  | t :: tl =>
      match lookup_audited_template_list tl (alt_name t) with
      | Some _ => false
      | None => no_dup_template_names tl
      end
  end.

Lemma lookup_audited_template_list_in : forall ts nm tpl,
  lookup_audited_template_list ts nm = Some tpl ->
  In tpl ts /\ alt_name tpl = nm.
Proof.
  induction ts as [|hd tl IH]; intros nm tpl H; simpl in H; [discriminate|].
  destruct (name_eqb (alt_name hd) nm) eqn:E.
  - inversion H; subst. apply name_eqb_eq in E. split; [left; reflexivity | exact E].
  - apply IH in H. destruct H as [Hin Hnm]. split; [right; exact Hin | exact Hnm].
Qed.

Lemma in_lookup_audited_template_list : forall ts t,
  In t ts -> exists t', lookup_audited_template_list ts (alt_name t) = Some t'.
Proof.
  induction ts as [|hd tl IH]; intros t Hin; [inversion Hin|].
  simpl. destruct (name_eqb (alt_name hd) (alt_name t)) eqn:E.
  - exists hd. reflexivity.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite name_eqb_refl in E. discriminate.
    + apply IH; exact Htl.
Qed.

Lemma no_dup_template_names_unique : forall ts t1 t2,
  no_dup_template_names ts = true ->
  In t1 ts -> In t2 ts ->
  alt_name t1 = alt_name t2 ->
  t1 = t2.
Proof.
  induction ts as [|hd tl IH]; intros t1 t2 Hnd H1 H2 Hnm; [inversion H1|].
  simpl in Hnd.
  destruct (lookup_audited_template_list tl (alt_name hd)) eqn:Hlu; [discriminate|].
  destruct H1 as [E1 | Ht1]; destruct H2 as [E2 | Ht2]; subst.
  - reflexivity.
  - destruct (in_lookup_audited_template_list tl t2 Ht2) as [t' Hlu'].
    rewrite <- Hnm in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - destruct (in_lookup_audited_template_list tl t1 Ht1) as [t' Hlu'].
    rewrite Hnm in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - apply IH; assumption.
Qed.

Theorem stage48_catalogue_wf : forall ptr64 char_signed file_cid t,
  In t (stage48_audited_libc_catalogue ptr64 char_signed file_cid) ->
  alt_name t <> nil /\ extern_fn_type_ok (alt_type t) = true.
Proof.
  intros ptr64 char_signed file_cid t Hin.
  assert (Hfa : forallb audited_template_wf
                  (stage48_audited_libc_catalogue ptr64 char_signed file_cid) = true).
  { unfold stage48_audited_libc_catalogue.
    destruct ptr64, char_signed; destruct (Z.gtb file_cid 0) eqn:Hfc;
      cbn; repeat rewrite Hfc; reflexivity. }
  rewrite forallb_forall in Hfa.
  specialize (Hfa t Hin). unfold audited_template_wf in Hfa.
  destruct (alt_name t); [discriminate | split; [discriminate | exact Hfa]].
Qed.

Theorem stage48_catalogue_names_unique : forall ptr64 char_signed file_cid t1 t2,
  In t1 (stage48_audited_libc_catalogue ptr64 char_signed file_cid) ->
  In t2 (stage48_audited_libc_catalogue ptr64 char_signed file_cid) ->
  alt_name t1 = alt_name t2 ->
  t1 = t2.
Proof.
  intros ptr64 char_signed file_cid t1 t2 H1 H2 Hnm.
  eapply no_dup_template_names_unique; [| exact H1 | exact H2 | exact Hnm].
  unfold stage48_audited_libc_catalogue.
  destruct ptr64, char_signed; destruct (Z.gtb file_cid 0);
    vm_compute; reflexivity.
Qed.

Theorem stage48_catalogue_rejects_variadic_and_unsafe : forall ptr64 char_signed file_cid,
  lookup_audited_libc_template ptr64 char_signed file_cid [112; 114; 105; 110; 116; 102] = None /\
  lookup_audited_libc_template ptr64 char_signed file_cid [115; 110; 112; 114; 105; 110; 116; 102] = None /\
  lookup_audited_libc_template ptr64 char_signed file_cid [115; 112; 114; 105; 110; 116; 102] = None /\
  lookup_audited_libc_template ptr64 char_signed file_cid [115; 99; 97; 110; 102] = None /\
  lookup_audited_libc_template ptr64 char_signed file_cid [102; 112; 114; 105; 110; 116; 102] = None /\
  lookup_audited_libc_template ptr64 char_signed file_cid [115; 121; 115; 116; 101; 109] = None.
Proof.
  intros ptr64 char_signed file_cid.
  unfold lookup_audited_libc_template, stage48_audited_libc_catalogue.
  destruct ptr64, char_signed; destruct (Z.gtb file_cid 0);
    repeat split; reflexivity.
Qed.

Lemma check_extern_specs_in_catalogue_in : forall ptr64 char_signed file_cid specs e,
  check_extern_specs_in_catalogue ptr64 char_signed file_cid specs = VOk tt ->
  In e specs ->
  exists tpl,
    In tpl (stage48_audited_libc_catalogue ptr64 char_signed file_cid) /\
    alt_name tpl = es_name e /\
    alt_type tpl = ss_type (es_sig e) /\
    alt_effect tpl = es_effect e.
Proof.
  intros ptr64 char_signed file_cid.
  induction specs as [|hd tl IH]; intros e Hchk Hin; [inversion Hin|].
  simpl in Hchk. unfold vbind in Hchk.
  destruct (check_extern_spec_in_catalogue ptr64 char_signed file_cid hd) as [[]|] eqn:Ehd;
    [|discriminate].
  destruct Hin as [Heq | Htl]; [| apply IH; assumption].
  subst hd. unfold check_extern_spec_in_catalogue in Ehd.
  destruct (lookup_audited_libc_template ptr64 char_signed file_cid (es_name e))
    as [tpl|] eqn:Hlu; [|discriminate].
  destruct (btype_eqb (ss_type (es_sig e)) (alt_type tpl) &&
            extern_effect_class_eqb (es_effect e) (alt_effect tpl)) eqn:Eeq; [|discriminate].
  apply andb_true_iff in Eeq. destruct Eeq as [Hty Heff].
  apply btype_eqb_eq in Hty. apply extern_effect_class_eqb_eq in Heff.
  unfold lookup_audited_libc_template in Hlu.
  apply lookup_audited_template_list_in in Hlu. destruct Hlu as [Hin_cat Hnm].
  exists tpl. repeat split; congruence.
Qed.

Theorem validate_extern_spec_table_audited_sound :
  forall ptr64 char_signed file_cid global_syms specs wl,
  validate_extern_spec_table_audited ptr64 char_signed file_cid global_syms specs = VOk wl ->
  wl = map es_sig specs /\
  (forall e, In e specs ->
     es_audited e = true /\
     extern_fn_type_ok (ss_type (es_sig e)) = true /\
     In (mk_id_binding (es_name e) (ss_id (es_sig e))) global_syms /\
     exists tpl,
       In tpl (stage48_audited_libc_catalogue ptr64 char_signed file_cid) /\
       alt_name tpl = es_name e /\
       alt_type tpl = ss_type (es_sig e) /\
       alt_effect tpl = es_effect e) /\
  (forall e1 e2, In e1 specs -> In e2 specs ->
     ss_id (es_sig e1) = ss_id (es_sig e2) -> e1 = e2).
Proof.
  intros ptr64 char_signed file_cid global_syms specs wl H.
  unfold validate_extern_spec_table_audited, vbind in H.
  destruct (validate_extern_spec_table global_syms specs) as [wl0|] eqn:Hval; [|discriminate].
  destruct (check_extern_specs_in_catalogue ptr64 char_signed file_cid specs) as [[]|] eqn:Hcat;
    [|discriminate].
  inversion H; subst wl.
  pose proof (validate_extern_spec_table_sound global_syms specs wl0 Hval)
    as [Hmap [Hok Huniq]].
  split; [exact Hmap|].
  split; [|exact Huniq].
  intros e Hin.
  destruct (Hok e Hin) as [Haud [_ [_ [_ [_ [_ [Hfn Hbind]]]]]]].
  repeat split; try assumption.
  eapply check_extern_specs_in_catalogue_in; eassumption.
Qed.

(* ========================================================================= *)
(* 6. Tier D Audited Variadic Libc Extern Catalogue (9 whitelisted externs)  *)
(* ========================================================================= *)

Record audited_vararg_libc_template : Type := mk_audited_vararg_libc_template {
  avt_name : list Z;
  avt_sig : bfunsig;
  avt_effect : extern_effect_class
}.

Record vararg_extern_spec_entry : Type := mk_vararg_extern_spec {
  ves_name : list Z;
  ves_sig : bfunsig;
  ves_effect : extern_effect_class;
  ves_audited : bool;
  ves_is_vararg_def : bool
}.

Definition vararg_funsig_wf (s : bfunsig) : bool :=
  match bfs_vararg_fixed_arity s with
  | Some n =>
      Z.gtb n 0 &&
      Z.eqb n (Z.of_nat (length (bfs_args s))) &&
      forallb extern_arg_type_ok (bfs_args s) &&
      extern_ret_type_ok (bfs_res s)
  | None => false
  end.

Definition check_no_vararg_def (is_vararg_def : bool) (fid : Z)
  : validation_result unit :=
  if is_vararg_def then VErr (UnsupportedAsmOrGnuExt fid) else VOk tt.

(* Canonical Tier D audited variadic libc extern catalogue:
   Strictly limited to the 9 whitelisted libc externs:
     printf, fprintf, snprintf, vsnprintf, sscanf, syslog, open, fcntl, ioctl.
   Unsafe/unwhitelisted variadic externs (sprintf, scanf, execl, my_vararg,
   system, etc.) and all variadic function definitions remain strictly rejected. *)
Definition tierd_audited_vararg_libc_catalogue
  (ptr64 char_signed : bool) (file_cid : Z) : list audited_vararg_libc_template :=
  let t_i32s := BTint BI32 BSigned false in
  let t_long_u := if ptr64 then BTlong BUnsigned false else BTint BI32 BUnsigned false in
  let t_size := t_long_u in
  let t_char := BTint BI8 (if char_signed then BSigned else BUnsigned) false in
  let t_void_p := BTpointer BTvoid false in
  let t_char_p := BTpointer t_char false in
  let t_file_p :=
    if Z.gtb file_cid 0 then BTpointer (BTstruct file_cid false) false else t_void_p in
  [ (* 1. printf(const char *fmt, ...) -> int *)
    mk_audited_vararg_libc_template
      [112; 114; 105; 110; 116; 102]
      (mk_bfunsig 0 [t_char_p] t_i32s (Some 1))
      ExtIoPure;
    (* 2. fprintf(FILE *stream, const char *fmt, ...) -> int *)
    mk_audited_vararg_libc_template
      [102; 112; 114; 105; 110; 116; 102]
      (mk_bfunsig 0 [t_file_p; t_char_p] t_i32s (Some 2))
      ExtIoPure;
    (* 3. snprintf(char *dst, size_t n, const char *fmt, ...) -> int *)
    mk_audited_vararg_libc_template
      [115; 110; 112; 114; 105; 110; 116; 102]
      (mk_bfunsig 0 [t_char_p; t_size; t_char_p] t_i32s (Some 3))
      ExtBoundedWriteDst;
    (* 4. vsnprintf(char *dst, size_t n, const char *fmt, ...) -> int *)
    mk_audited_vararg_libc_template
      [118; 115; 110; 112; 114; 105; 110; 116; 102]
      (mk_bfunsig 0 [t_char_p; t_size; t_char_p] t_i32s (Some 3))
      ExtBoundedWriteDst;
    (* 5. sscanf(const char *str, const char *fmt, ...) -> int *)
    mk_audited_vararg_libc_template
      [115; 115; 99; 97; 110; 102]
      (mk_bfunsig 0 [t_char_p; t_char_p] t_i32s (Some 2))
      ExtBoundedWriteDst;
    (* 6. syslog(int prio, const char *fmt, ...) -> void *)
    mk_audited_vararg_libc_template
      [115; 121; 115; 108; 111; 103]
      (mk_bfunsig 0 [t_i32s; t_char_p] BTvoid (Some 2))
      ExtIoPure;
    (* 7. open(const char *path, int flags, ...) -> int *)
    mk_audited_vararg_libc_template
      [111; 112; 101; 110]
      (mk_bfunsig 0 [t_char_p; t_i32s] t_i32s (Some 2))
      ExtIoPure;
    (* 8. fcntl(int fd, int cmd, ...) -> int *)
    mk_audited_vararg_libc_template
      [102; 99; 110; 116; 108]
      (mk_bfunsig 0 [t_i32s; t_i32s] t_i32s (Some 2))
      ExtIoPure;
    (* 9. ioctl(int fd, unsigned long req, ...) -> int *)
    mk_audited_vararg_libc_template
      [105; 111; 99; 116; 108]
      (mk_bfunsig 0 [t_i32s; t_long_u] t_i32s (Some 2))
      ExtIoPure
  ].

Fixpoint lookup_audited_vararg_template_list
  (ts : list audited_vararg_libc_template) (nm : list Z)
  : option audited_vararg_libc_template :=
  match ts with
  | nil => None
  | t :: tl =>
      if name_eqb (avt_name t) nm then Some t
      else lookup_audited_vararg_template_list tl nm
  end.

Definition lookup_audited_vararg_libc_template
  (ptr64 char_signed : bool) (file_cid : Z) (nm : list Z)
  : option audited_vararg_libc_template :=
  lookup_audited_vararg_template_list
    (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) nm.

Fixpoint lookup_vararg_extern_spec (specs : list vararg_extern_spec_entry) (sid : Z)
  : option vararg_extern_spec_entry :=
  match specs with
  | nil => None
  | e :: tl =>
      if Z.eqb (bfs_id (ves_sig e)) sid then Some e
      else lookup_vararg_extern_spec tl sid
  end.

Definition check_vararg_extern_spec_entry (global_syms : list id_binding)
  (e : vararg_extern_spec_entry) : validation_result unit :=
  let s := ves_sig e in
  if ves_is_vararg_def e then
    VErr (UnsupportedAsmOrGnuExt (bfs_id s))
  else if negb (ves_audited e) then
    VErr (UnresolvedExtern (bfs_id s))
  else
    match ves_name e with
    | nil => VErr (CrossTuInterfaceMismatch (bfs_id s))
    | _ :: _ =>
        if negb (Z.gtb (bfs_id s) 0) then
          VErr (CrossTuInterfaceMismatch (bfs_id s))
        else if negb (vararg_funsig_wf s) then
          VErr (CrossTuInterfaceMismatch (bfs_id s))
        else
          match lookup_id_by_name global_syms (ves_name e),
                lookup_name_by_id global_syms (bfs_id s) with
          | Some gid, Some gnm =>
              if Z.eqb gid (bfs_id s) && name_eqb gnm (ves_name e) then
                VOk tt
              else
                VErr (CrossTuInterfaceMismatch (bfs_id s))
          | _, _ => VErr (CrossTuInterfaceMismatch (bfs_id s))
          end
    end.

Fixpoint check_vararg_extern_spec_entries (global_syms : list id_binding)
  (specs : list vararg_extern_spec_entry) : validation_result unit :=
  match specs with
  | nil => VOk tt
  | e :: tl =>
      vbind (check_vararg_extern_spec_entry global_syms e) (fun _ =>
        match lookup_vararg_extern_spec tl (bfs_id (ves_sig e)) with
        | Some _ => VErr (DuplicateStrongSymbol (bfs_id (ves_sig e)))
        | None => check_vararg_extern_spec_entries global_syms tl
        end)
  end.

Definition check_vararg_extern_spec_in_catalogue
  (ptr64 char_signed : bool) (file_cid : Z)
  (e : vararg_extern_spec_entry) : validation_result unit :=
  if ves_is_vararg_def e then
    VErr (UnsupportedAsmOrGnuExt (bfs_id (ves_sig e)))
  else
    match lookup_audited_vararg_libc_template ptr64 char_signed file_cid (ves_name e) with
    | None => VErr (UnresolvedExtern (bfs_id (ves_sig e)))
    | Some tpl =>
        if bfunsig_proto_eqb (ves_sig e) (avt_sig tpl) &&
           extern_effect_class_eqb (ves_effect e) (avt_effect tpl) then
          VOk tt
        else
          VErr (CrossTuInterfaceMismatch (bfs_id (ves_sig e)))
    end.

Fixpoint check_vararg_extern_specs_in_catalogue
  (ptr64 char_signed : bool) (file_cid : Z)
  (specs : list vararg_extern_spec_entry) : validation_result unit :=
  match specs with
  | nil => VOk tt
  | e :: tl =>
      vbind (check_vararg_extern_spec_in_catalogue ptr64 char_signed file_cid e) (fun _ =>
        check_vararg_extern_specs_in_catalogue ptr64 char_signed file_cid tl)
  end.

Definition validate_vararg_extern_table_audited
  (ptr64 char_signed : bool) (file_cid : Z)
  (global_syms : list id_binding) (specs : list vararg_extern_spec_entry)
  : validation_result (list bfunsig) :=
  vbind (check_vararg_extern_spec_entries global_syms specs) (fun _ =>
    vbind (check_vararg_extern_specs_in_catalogue ptr64 char_signed file_cid specs)
      (fun _ => VOk (map ves_sig specs))).

Definition audited_vararg_template_wf (t : audited_vararg_libc_template) : bool :=
  match avt_name t with
  | nil => false
  | _ :: _ => vararg_funsig_wf (avt_sig t)
  end.

Fixpoint no_dup_vararg_template_names (ts : list audited_vararg_libc_template) : bool :=
  match ts with
  | nil => true
  | t :: tl =>
      match lookup_audited_vararg_template_list tl (avt_name t) with
      | Some _ => false
      | None => no_dup_vararg_template_names tl
      end
  end.

Lemma lookup_audited_vararg_template_list_in : forall ts nm tpl,
  lookup_audited_vararg_template_list ts nm = Some tpl ->
  In tpl ts /\ avt_name tpl = nm.
Proof.
  induction ts as [|hd tl IH]; intros nm tpl H; simpl in H; [discriminate|].
  destruct (name_eqb (avt_name hd) nm) eqn:E.
  - inversion H; subst. apply name_eqb_eq in E. split; [left; reflexivity | exact E].
  - apply IH in H. destruct H as [Hin Hnm]. split; [right; exact Hin | exact Hnm].
Qed.

Lemma in_lookup_audited_vararg_template_list : forall ts t,
  In t ts -> exists t', lookup_audited_vararg_template_list ts (avt_name t) = Some t'.
Proof.
  induction ts as [|hd tl IH]; intros t Hin; [inversion Hin|].
  simpl. destruct (name_eqb (avt_name hd) (avt_name t)) eqn:E.
  - exists hd. reflexivity.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite name_eqb_refl in E. discriminate.
    + apply IH; exact Htl.
Qed.

Lemma no_dup_vararg_template_names_unique : forall ts t1 t2,
  no_dup_vararg_template_names ts = true ->
  In t1 ts -> In t2 ts ->
  avt_name t1 = avt_name t2 ->
  t1 = t2.
Proof.
  induction ts as [|hd tl IH]; intros t1 t2 Hnd H1 H2 Hnm; [inversion H1|].
  simpl in Hnd.
  destruct (lookup_audited_vararg_template_list tl (avt_name hd)) eqn:Hlu; [discriminate|].
  destruct H1 as [E1 | Ht1]; destruct H2 as [E2 | Ht2]; subst.
  - reflexivity.
  - destruct (in_lookup_audited_vararg_template_list tl t2 Ht2) as [t' Hlu'].
    rewrite <- Hnm in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - destruct (in_lookup_audited_vararg_template_list tl t1 Ht1) as [t' Hlu'].
    rewrite Hnm in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - apply IH; assumption.
Qed.

Lemma in_lookup_vararg_extern_spec : forall specs e,
  In e specs -> exists e', lookup_vararg_extern_spec specs (bfs_id (ves_sig e)) = Some e'.
Proof.
  induction specs as [|hd tl IH]; intros e Hin; [inversion Hin|].
  simpl. destruct (Z.eqb (bfs_id (ves_sig hd)) (bfs_id (ves_sig e))) eqn:E.
  - exists hd. reflexivity.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite Z.eqb_refl in E. discriminate.
    + apply IH; exact Htl.
Qed.

Lemma vararg_funsig_wf_inv : forall s,
  vararg_funsig_wf s = true ->
  exists n,
    bfs_vararg_fixed_arity s = Some n /\
    n > 0 /\
    n = Z.of_nat (length (bfs_args s)) /\
    forallb extern_arg_type_ok (bfs_args s) = true /\
    extern_ret_type_ok (bfs_res s) = true.
Proof.
  intros s H. unfold vararg_funsig_wf in H.
  destruct (bfs_vararg_fixed_arity s) as [n|] eqn:Efa; [|discriminate].
  repeat match goal with
  | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
  end.
  apply Z.gtb_lt in H. apply Z.eqb_eq in H2.
  exists n. repeat split; try assumption; lia.
Qed.

Theorem tierd_vararg_catalogue_len : forall ptr64 char_signed file_cid,
  length (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) = 9%nat.
Proof.
  intros ptr64 char_signed file_cid. reflexivity.
Qed.

Theorem tierd_vararg_catalogue_wf : forall ptr64 char_signed file_cid t,
  In t (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) ->
  avt_name t <> nil /\
  exists n,
    bfs_vararg_fixed_arity (avt_sig t) = Some n /\
    n > 0 /\
    n = Z.of_nat (length (bfs_args (avt_sig t))) /\
    forallb extern_arg_type_ok (bfs_args (avt_sig t)) = true /\
    extern_ret_type_ok (bfs_res (avt_sig t)) = true.
Proof.
  intros ptr64 char_signed file_cid t Hin.
  assert (Hfa : forallb audited_vararg_template_wf
                  (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) = true).
  { unfold tierd_audited_vararg_libc_catalogue.
    destruct ptr64, char_signed; destruct (Z.gtb file_cid 0) eqn:Hfc;
      cbn; repeat rewrite Hfc; reflexivity. }
  rewrite forallb_forall in Hfa.
  specialize (Hfa t Hin). unfold audited_vararg_template_wf in Hfa.
  destruct (avt_name t); [discriminate|].
  split; [discriminate|].
  apply vararg_funsig_wf_inv. exact Hfa.
Qed.

Theorem tierd_vararg_catalogue_names_unique : forall ptr64 char_signed file_cid t1 t2,
  In t1 (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) ->
  In t2 (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) ->
  avt_name t1 = avt_name t2 ->
  t1 = t2.
Proof.
  intros ptr64 char_signed file_cid t1 t2 H1 H2 Hnm.
  eapply no_dup_vararg_template_names_unique; [| exact H1 | exact H2 | exact Hnm].
  unfold tierd_audited_vararg_libc_catalogue.
  destruct ptr64, char_signed; destruct (Z.gtb file_cid 0);
    vm_compute; reflexivity.
Qed.

Theorem tierd_vararg_catalogue_rejects_unwhitelisted : forall ptr64 char_signed file_cid,
  lookup_audited_vararg_libc_template ptr64 char_signed file_cid [115; 112; 114; 105; 110; 116; 102] = None /\
  lookup_audited_vararg_libc_template ptr64 char_signed file_cid [115; 99; 97; 110; 102] = None /\
  lookup_audited_vararg_libc_template ptr64 char_signed file_cid [101; 120; 101; 99; 108] = None /\
  lookup_audited_vararg_libc_template ptr64 char_signed file_cid [109; 121; 95; 118; 97; 114; 97; 114; 103] = None /\
  lookup_audited_vararg_libc_template ptr64 char_signed file_cid [115; 121; 115; 116; 101; 109] = None.
Proof.
  intros ptr64 char_signed file_cid.
  unfold lookup_audited_vararg_libc_template, tierd_audited_vararg_libc_catalogue.
  destruct ptr64, char_signed; destruct (Z.gtb file_cid 0);
    repeat split; reflexivity.
Qed.

Theorem validate_vararg_extern_rejects_def :
  forall ptr64 char_signed file_cid global_syms e tl,
  ves_is_vararg_def e = true ->
  validate_vararg_extern_table_audited ptr64 char_signed file_cid global_syms (e :: tl) =
    VErr (UnsupportedAsmOrGnuExt (bfs_id (ves_sig e))).
Proof.
  intros ptr64 char_signed file_cid global_syms e tl Hdef.
  unfold validate_vararg_extern_table_audited; simpl.
  unfold check_vararg_extern_spec_entry; rewrite Hdef; reflexivity.
Qed.

Lemma check_vararg_extern_spec_entry_ok : forall global_syms e,
  check_vararg_extern_spec_entry global_syms e = VOk tt ->
  ves_is_vararg_def e = false /\
  ves_audited e = true /\
  ves_name e <> nil /\
  bfs_id (ves_sig e) > 0 /\
  vararg_funsig_wf (ves_sig e) = true /\
  In (mk_id_binding (ves_name e) (bfs_id (ves_sig e))) global_syms.
Proof.
  intros global_syms e H. unfold check_vararg_extern_spec_entry in H.
  destruct (ves_is_vararg_def e) eqn:Hdef; [discriminate|].
  destruct (ves_audited e) eqn:Haud; [|discriminate].
  destruct (ves_name e) as [|c cs] eqn:Enm; [discriminate|].
  destruct (Z.gtb (bfs_id (ves_sig e)) 0) eqn:Hpos; [|discriminate].
  destruct (vararg_funsig_wf (ves_sig e)) eqn:Hwf; [|discriminate].
  destruct (lookup_id_by_name global_syms (c :: cs)) as [gid|] eqn:Hl1; [|discriminate].
  destruct (lookup_name_by_id global_syms (bfs_id (ves_sig e))) as [gnm|] eqn:Hl2; [|discriminate].
  destruct (Z.eqb gid (bfs_id (ves_sig e)) && name_eqb gnm (c :: cs)) eqn:Eeq; [|discriminate].
  apply andb_true_iff in Eeq; destruct Eeq as [Hgid _].
  apply Z.eqb_eq in Hgid; subst gid.
  apply Z.gtb_lt in Hpos; apply lookup_id_by_name_in in Hl1.
  repeat split; try assumption; try lia; discriminate.
Qed.

Lemma check_vararg_extern_spec_entries_in : forall global_syms specs e,
  check_vararg_extern_spec_entries global_syms specs = VOk tt ->
  In e specs ->
  check_vararg_extern_spec_entry global_syms e = VOk tt.
Proof.
  induction specs as [|hd tl IH]; intros e Hchk Hin; [inversion Hin|].
  simpl in Hchk; unfold vbind in Hchk.
  destruct (check_vararg_extern_spec_entry global_syms hd) as [[]|] eqn:Ehd; [|discriminate].
  destruct (lookup_vararg_extern_spec tl (bfs_id (ves_sig hd))); [discriminate|].
  destruct Hin as [Heq | Htl]; [subst; exact Ehd | apply IH; assumption].
Qed.

Lemma check_vararg_extern_spec_entries_unique : forall global_syms specs e1 e2,
  check_vararg_extern_spec_entries global_syms specs = VOk tt ->
  In e1 specs -> In e2 specs ->
  bfs_id (ves_sig e1) = bfs_id (ves_sig e2) ->
  e1 = e2.
Proof.
  induction specs as [|hd tl IH]; intros e1 e2 Hchk Hin1 Hin2 Hid; [inversion Hin1|].
  simpl in Hchk; unfold vbind in Hchk.
  destruct (check_vararg_extern_spec_entry global_syms hd) as [[]|]; [|discriminate].
  destruct (lookup_vararg_extern_spec tl (bfs_id (ves_sig hd))) eqn:Hlu; [discriminate|].
  destruct Hin1 as [E1 | H1]; destruct Hin2 as [E2 | H2]; subst.
  - reflexivity.
  - destruct (in_lookup_vararg_extern_spec tl e2 H2) as [e' Hlu'].
    rewrite <- Hid in Hlu'; rewrite Hlu in Hlu'; discriminate.
  - destruct (in_lookup_vararg_extern_spec tl e1 H1) as [e' Hlu'].
    rewrite Hid in Hlu'; rewrite Hlu in Hlu'; discriminate.
  - eapply IH; eassumption.
Qed.

Lemma check_vararg_extern_specs_in_catalogue_in : forall ptr64 char_signed file_cid specs e,
  check_vararg_extern_specs_in_catalogue ptr64 char_signed file_cid specs = VOk tt ->
  In e specs ->
  exists tpl,
    In tpl (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) /\
    avt_name tpl = ves_name e /\
    bfunsig_proto_eqb (ves_sig e) (avt_sig tpl) = true /\
    avt_effect tpl = ves_effect e.
Proof.
  intros ptr64 char_signed file_cid.
  induction specs as [|hd tl IH]; intros e Hchk Hin; [inversion Hin|].
  simpl in Hchk; unfold vbind in Hchk.
  destruct (check_vararg_extern_spec_in_catalogue ptr64 char_signed file_cid hd)
    as [[]|] eqn:Ehd; [|discriminate].
  destruct Hin as [Heq | Htl]; [|apply IH; assumption].
  subst hd; unfold check_vararg_extern_spec_in_catalogue in Ehd.
  destruct (ves_is_vararg_def e); [discriminate|].
  destruct (lookup_audited_vararg_libc_template ptr64 char_signed file_cid (ves_name e))
    as [tpl|] eqn:Hlu; [|discriminate].
  destruct (bfunsig_proto_eqb (ves_sig e) (avt_sig tpl) &&
            extern_effect_class_eqb (ves_effect e) (avt_effect tpl)) eqn:Eeq; [|discriminate].
  apply andb_true_iff in Eeq; destruct Eeq as [Hpr Heff].
  apply extern_effect_class_eqb_eq in Heff.
  unfold lookup_audited_vararg_libc_template in Hlu.
  apply lookup_audited_vararg_template_list_in in Hlu; destruct Hlu as [Hin_cat Hnm].
  exists tpl; repeat split; congruence.
Qed.

Theorem validate_vararg_extern_table_audited_sound :
  forall ptr64 char_signed file_cid global_syms specs wl,
  validate_vararg_extern_table_audited ptr64 char_signed file_cid global_syms specs = VOk wl ->
  wl = map ves_sig specs /\
  (forall e, In e specs ->
     ves_is_vararg_def e = false /\
     ves_audited e = true /\
     bfs_id (ves_sig e) > 0 /\
     vararg_funsig_wf (ves_sig e) = true /\
     In (mk_id_binding (ves_name e) (bfs_id (ves_sig e))) global_syms /\
     exists tpl,
       In tpl (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) /\
       avt_name tpl = ves_name e /\
       bfunsig_proto_eqb (ves_sig e) (avt_sig tpl) = true /\
       avt_effect tpl = ves_effect e) /\
  (forall e1 e2, In e1 specs -> In e2 specs ->
     bfs_id (ves_sig e1) = bfs_id (ves_sig e2) -> e1 = e2).
Proof.
  intros ptr64 char_signed file_cid global_syms specs wl H.
  unfold validate_vararg_extern_table_audited, vbind in H.
  destruct (check_vararg_extern_spec_entries global_syms specs) as [[]|] eqn:Hent;
    [|discriminate].
  destruct (check_vararg_extern_specs_in_catalogue ptr64 char_signed file_cid specs)
    as [[]|] eqn:Hcat; [|discriminate].
  inversion H; subst wl.
  split; [reflexivity|].
  split.
  - intros e Hin.
    pose proof (check_vararg_extern_spec_entry_ok global_syms e
                  (check_vararg_extern_spec_entries_in global_syms specs e Hent Hin))
      as [Hdef [Haud [_ [Hpos [Hwf Hbind]]]]].
    repeat split; try assumption.
    eapply check_vararg_extern_specs_in_catalogue_in; eassumption.
  - intros e1 e2 Hin1 Hin2 Hid.
    eapply check_vararg_extern_spec_entries_unique; eassumption.
Qed.
