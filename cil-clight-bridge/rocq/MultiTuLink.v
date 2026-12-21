(** * MultiTuLink: Decidable Multi-TU / Multi-File linking validator proved
      directly against upstream CompCert 3.18 Linking, Ctypes, and ClightBigstep.

    Directly imports upstream compcert.common.Linking, compcert.cfrontend.Ctypes,
    compcert.cfrontend.Clight, and compcert.cfrontend.ClightBigstep (zero manual
    CompCert mirrors). *)

From Stdlib Require Import ZArith Lia Bool List String.
From compcert.lib Require Import Maps Coqlib.
From compcert.common Require Import AST Errors Linking.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightValidator
  ValidatorSoundness.
From CilClightBridge Require Export MultiTuIdExtern.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Multi-TU Interface Types (defined in and re-exported from              *)
(*    MultiTuIdExtern; sym_sig_eqb_eq kept as a top-level theorem here)      *)
(* ========================================================================= *)

Theorem sym_sig_eqb_eq : forall s1 s2,
  sym_sig_eqb s1 s2 = true <-> s1 = s2.
Proof.
  exact sym_sig_eqb_eq_aux.
Qed.

(* ========================================================================= *)
(* 2. Decidable Multi-TU Validation Checks                                   *)
(* ========================================================================= *)

Fixpoint lookup_cil_func (fs : list cil_function) (fid : Z) : option cil_function :=
  match fs with
  | nil => None
  | f :: tl => if Z.eqb (cf_id f) fid then Some f else lookup_cil_func tl fid
  end.

Fixpoint lookup_cil_global (gs : list global_var_desc) (gid : Z) : option global_var_desc :=
  match gs with
  | nil => None
  | g :: tl => if Z.eqb (gv_id g) gid then Some g else lookup_cil_global tl gid
  end.

Definition check_export_matches_tu (cp : cil_program) (s : sym_sig)
  : validation_result unit :=
  if negb (Z.gtb (ss_id s) 0) then
    VErr (CrossTuInterfaceMismatch (ss_id s))
  else if ss_is_func s then
    match lookup_cil_func (cp_functions cp) (ss_id s) with
    | None => VErr (CrossTuInterfaceMismatch (ss_id s))
    | Some cf =>
        let fn_ty := BTfunction (map snd (cf_params cf)) (cf_return cf) in
        if btype_eqb (ss_type s) fn_ty &&
           negb (ss_readonly s) && negb (ss_volatile s) then
          VOk tt
        else
          VErr (CrossTuInterfaceMismatch (ss_id s))
    end
  else
    match lookup_cil_global (cp_globals cp) (ss_id s) with
    | None => VErr (CrossTuInterfaceMismatch (ss_id s))
    | Some g =>
        let has_init := match gv_init g with | nil => false | _ :: _ => true end in
        if has_init &&
           btype_eqb (ss_type s) (gv_type g) &&
           Bool.eqb (ss_readonly s) (gv_readonly g) &&
           Bool.eqb (ss_volatile s) (gv_volatile g) then
          VOk tt
        else
          VErr (CrossTuInterfaceMismatch (ss_id s))
    end.

Fixpoint check_exports_match_tu (cp : cil_program) (exps : list sym_sig)
  : validation_result unit :=
  match exps with
  | nil => VOk tt
  | s :: tl =>
      vbind (check_export_matches_tu cp s) (fun _ => check_exports_match_tu cp tl)
  end.

Fixpoint check_no_dup_exports (exps : list sym_sig) : validation_result unit :=
  match exps with
  | nil => VOk tt
  | s :: tl =>
      if negb (Z.gtb (ss_id s) 0) then
        VErr (DuplicateStrongSymbol (ss_id s))
      else
        match lookup_sym tl (ss_id s) with
        | Some _ => VErr (DuplicateStrongSymbol (ss_id s))
        | None => check_no_dup_exports tl
        end
  end.

Fixpoint check_composites_pair_compat (ce1 ce2 : list comp_desc)
  : validation_result unit :=
  match ce1 with
  | nil => VOk tt
  | c1 :: tl =>
      match lookup_comp ce2 (cd_id c1) with
      | None => check_composites_pair_compat tl ce2
      | Some c2 =>
          match check_composite_pair c1 c2 with
          | VOk tt => check_composites_pair_compat tl ce2
          | VErr _ => VErr (CrossTuCompositeMismatch (cd_id c1))
          end
      end
  end.

Fixpoint check_composites_against_rest (ce : list comp_desc) (rest : list tu_unit)
  : validation_result unit :=
  match rest with
  | nil => VOk tt
  | u :: tl =>
      vbind (check_composites_pair_compat ce (cp_composites (tu_cil u)))
        (fun _ => check_composites_against_rest ce tl)
  end.

Fixpoint check_all_composites_compat (tus : list tu_unit) : validation_result unit :=
  match tus with
  | nil => VOk tt
  | u :: tl =>
      vbind (check_composites_against_rest (cp_composites (tu_cil u)) tl)
        (fun _ => check_all_composites_compat tl)
  end.

Fixpoint check_all_tus_valid (md0 : cil_machdep) (cfg0 : compcert_target_cfg)
  (main0 : Z) (tus : list tu_unit) : validation_result unit :=
  match tus with
  | nil => VOk tt
  | u :: tl =>
      if negb (cil_machdep_eqb (cp_machdep (tu_cil u)) md0) then
        VErr (MachdepMismatch 40)
      else if negb (compcert_target_cfg_eqb (kp_target (tu_clight u)) cfg0) then
        VErr (MachdepMismatch 41)
      else if negb (Z.eqb (cp_main (tu_cil u)) main0) then
        VErr (ControlFlowMismatch 91)
      else
        vbind (validate_program (tu_cil u) (tu_clight u)) (fun _ =>
          vbind (check_exports_match_tu (tu_cil u) (tu_exports u)) (fun _ =>
            check_all_tus_valid md0 cfg0 main0 tl))
  end.

(* Import/export signature compatibility:
   - Exact signature equality is always accepted.
   - An extern incomplete array declaration (`BTarray elem 0 vol`, `ss_is_func = false`)
     is compatible with a complete global array definition (`BTarray elem len vol`,
     `len > 0`, `btype_complete_object elem = true`) with identical ID and qualifiers.
   - Incompatible element types, qualifiers, non-positive lengths, or function/object
     mismatches are strictly rejected. *)
Definition sym_sig_import_matches_export (imp exp : sym_sig) : bool :=
  if sym_sig_eqb imp exp then true
  else
    Z.eqb (ss_id imp) (ss_id exp) &&
    negb (ss_is_func imp) &&
    negb (ss_is_func exp) &&
    Bool.eqb (ss_readonly imp) (ss_readonly exp) &&
    Bool.eqb (ss_volatile imp) (ss_volatile exp) &&
    match ss_type imp, ss_type exp with
    | BTarray elem1 0 vol1, BTarray elem2 len2 vol2 =>
        btype_complete_object elem1 &&
        btype_eqb elem1 elem2 &&
        Bool.eqb vol1 vol2 &&
        Z.gtb len2 0
    | _, _ => false
    end.

Definition check_import_resolved (all_exps whitelist : list sym_sig) (imp : sym_sig)
  : validation_result unit :=
  if negb (Z.gtb (ss_id imp) 0) then
    VErr (UnresolvedExtern (ss_id imp))
  else
    match lookup_sym all_exps (ss_id imp) with
    | Some exp =>
        if sym_sig_import_matches_export imp exp then VOk tt
        else VErr (CrossTuInterfaceMismatch (ss_id imp))
    | None =>
        match lookup_sym whitelist (ss_id imp) with
        | Some wl =>
            if sym_sig_eqb imp wl then VOk tt
            else VErr (CrossTuInterfaceMismatch (ss_id imp))
        | None =>
            VErr (UnresolvedExtern (ss_id imp))
        end
    end.

Fixpoint check_imports_list (all_exps whitelist imps : list sym_sig)
  : validation_result unit :=
  match imps with
  | nil => VOk tt
  | imp :: tl =>
      vbind (check_import_resolved all_exps whitelist imp)
        (fun _ => check_imports_list all_exps whitelist tl)
  end.

Fixpoint check_all_imports_resolved (all_exps whitelist : list sym_sig)
  (tus : list tu_unit) : validation_result unit :=
  match tus with
  | nil => VOk tt
  | u :: tl =>
      vbind (check_imports_list all_exps whitelist (tu_imports u))
        (fun _ => check_all_imports_resolved all_exps whitelist tl)
  end.

Definition validate_multi_tu (whitelist : list sym_sig) (tus : list tu_unit)
  : validation_result unit :=
  match tus with
  | nil => VErr (ControlFlowMismatch 90)
  | u0 :: _ =>
      let md0 := cp_machdep (tu_cil u0) in
      let cfg0 := kp_target (tu_clight u0) in
      let main0 := cp_main (tu_cil u0) in
      let all_exps := flat_map tu_exports tus in
      vbind (check_all_tus_valid md0 cfg0 main0 tus) (fun _ =>
        vbind (check_all_composites_compat tus) (fun _ =>
          vbind (check_no_dup_exports all_exps) (fun _ =>
            check_all_imports_resolved all_exps whitelist tus)))
  end.

(* ========================================================================= *)
(* 3. Pure Structural Inversion Theorems (Closed under global context)       *)
(* ========================================================================= *)

Lemma lookup_sym_in : forall ss sid s,
  lookup_sym ss sid = Some s -> In s ss /\ ss_id s = sid.
Proof.
  induction ss as [|hd tl IH]; intros sid s H; simpl in H; [discriminate|].
  destruct (Z.eqb (ss_id hd) sid) eqn:E.
  - inversion H; subst. apply Z.eqb_eq in E. split; [left; reflexivity | exact E].
  - apply IH in H. destruct H as [Hin Hid]. split; [right; exact Hin | exact Hid].
Qed.

Lemma in_lookup_sym : forall ss s,
  In s ss -> exists s', lookup_sym ss (ss_id s) = Some s' /\ ss_id s' = ss_id s.
Proof.
  induction ss as [|hd tl IH]; intros s Hin; simpl in Hin; [contradiction|].
  simpl. destruct (Z.eqb (ss_id hd) (ss_id s)) eqn:E.
  - apply Z.eqb_eq in E. exists hd. split; [reflexivity | exact E].
  - destruct Hin as [Heq | Htl].
    + subst. rewrite Z.eqb_refl in E. discriminate.
    + apply IH; exact Htl.
Qed.

Lemma check_no_dup_exports_unique : forall ss s1 s2,
  check_no_dup_exports ss = VOk tt ->
  In s1 ss -> In s2 ss -> ss_id s1 = ss_id s2 -> s1 = s2.
Proof.
  induction ss as [|hd tl IH]; intros s1 s2 Hnd Hin1 Hin2 Hid; [inversion Hin1|].
  simpl in Hnd.
  destruct (Z.gtb (ss_id hd) 0) eqn:Hpos; [|discriminate].
  destruct (lookup_sym tl (ss_id hd)) eqn:Hlu; [discriminate|].
  destruct Hin1 as [E1 | H1]; destruct Hin2 as [E2 | H2]; subst.
  - reflexivity.
  - destruct (in_lookup_sym tl s2 H2) as [s' [Hlu' _]].
    rewrite <- Hid in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - destruct (in_lookup_sym tl s1 H1) as [s' [Hlu' _]].
    rewrite Hid in Hlu'. rewrite Hlu in Hlu'. discriminate.
  - apply IH; assumption.
Qed.

Lemma check_no_dup_exports_pos : forall ss s,
  check_no_dup_exports ss = VOk tt -> In s ss -> ss_id s > 0.
Proof.
  induction ss as [|hd tl IH]; intros s Hnd Hin; [inversion Hin|].
  simpl in Hnd.
  destruct (Z.gtb (ss_id hd) 0) eqn:Hpos; [|discriminate].
  destruct (lookup_sym tl (ss_id hd)) eqn:Hlu; [discriminate|].
  destruct Hin as [Heq | Htl].
  - subst. apply Z.gtb_lt in Hpos. lia.
  - apply IH; assumption.
Qed.

Lemma check_no_dup_exports_lookup : forall ss s,
  check_no_dup_exports ss = VOk tt -> In s ss -> lookup_sym ss (ss_id s) = Some s.
Proof.
  intros ss s Hnd Hin.
  destruct (in_lookup_sym ss s Hin) as [s' [Hlu Hid]].
  destruct (lookup_sym_in ss (ss_id s) s' Hlu) as [Hin' _].
  pose proof (check_no_dup_exports_unique ss s' s Hnd Hin' Hin Hid) as Heq.
  subst. exact Hlu.
Qed.

Lemma check_all_tus_valid_in : forall md0 cfg0 main0 tus u,
  check_all_tus_valid md0 cfg0 main0 tus = VOk tt ->
  In u tus ->
  cp_machdep (tu_cil u) = md0 /\
  kp_target (tu_clight u) = cfg0 /\
  cp_main (tu_cil u) = main0 /\
  validate_program (tu_cil u) (tu_clight u) = VOk tt /\
  check_exports_match_tu (tu_cil u) (tu_exports u) = VOk tt.
Proof.
  induction tus as [|hd tl IH]; intros u H Hin; [inversion Hin|].
  simpl in H.
  destruct (cil_machdep_eqb (cp_machdep (tu_cil hd)) md0) eqn:Emd; [|discriminate].
  destruct (compcert_target_cfg_eqb (kp_target (tu_clight hd)) cfg0) eqn:Ecfg; [|discriminate].
  destruct (Z.eqb (cp_main (tu_cil hd)) main0) eqn:Emn; [|discriminate].
  destruct (validate_program (tu_cil hd) (tu_clight hd)) as [[]|] eqn:Evp; [|discriminate].
  destruct (check_exports_match_tu (tu_cil hd) (tu_exports hd)) as [[]|] eqn:Eex; [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst.
    apply cil_machdep_eqb_eq in Emd.
    apply compcert_target_cfg_eqb_eq in Ecfg.
    apply Z.eqb_eq in Emn.
    repeat split; assumption.
  - apply IH; assumption.
Qed.

Lemma check_composites_pair_compat_sound : forall ce1 ce2 c1 c2,
  check_composites_pair_compat ce1 ce2 = VOk tt ->
  In c1 ce1 ->
  lookup_comp ce2 (cd_id c1) = Some c2 ->
  c1 = c2.
Proof.
  induction ce1 as [|hd tl IH]; intros ce2 c1 c2 Hchk Hin Hlu; [inversion Hin|].
  simpl in Hchk.
  destruct (lookup_comp ce2 (cd_id hd)) as [c2'|] eqn:Elu.
  - destruct (check_composite_pair hd c2') as [[]|] eqn:Ecp; [|discriminate].
    destruct Hin as [Heq | Htl].
    + subst. rewrite Elu in Hlu. inversion Hlu; subst.
      apply check_composite_pair_eq. exact Ecp.
    + eapply IH; eassumption.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite Elu in Hlu. discriminate.
    + eapply IH; eassumption.
Qed.

Lemma lookup_comp_in_unique : forall ce c,
  no_dup_comp_ids ce = true ->
  In c ce ->
  lookup_comp ce (cd_id c) = Some c.
Proof.
  induction ce as [|hd tl IH]; intros c Hnd Hin; [inversion Hin|].
  simpl in Hnd. apply andb_true_iff in Hnd. destruct Hnd as [Hnot Hnd'].
  simpl. destruct (Z.eqb (cd_id hd) (cd_id c)) eqn:Eid.
  - destruct Hin as [Heq | Htl].
    + subst. reflexivity.
    + apply Z.eqb_eq in Eid.
      assert (Hhas : has_comp_id (cd_id hd) tl = true).
      { clear - Htl Eid. induction tl as [|x xs IHx]; [inversion Htl|].
        simpl. destruct Htl as [E | Hxs].
        - subst. rewrite Eid, Z.eqb_refl. reflexivity.
        - rewrite (IHx Hxs). apply orb_true_r. }
      rewrite Hhas in Hnot. discriminate.
  - destruct Hin as [Heq | Htl].
    + subst. rewrite Z.eqb_refl in Eid. discriminate.
    + apply IH; assumption.
Qed.

Lemma check_composites_against_rest_in : forall ce rest u,
  check_composites_against_rest ce rest = VOk tt ->
  In u rest ->
  check_composites_pair_compat ce (cp_composites (tu_cil u)) = VOk tt.
Proof.
  induction rest as [|hd tl IH]; intros u H Hin; [inversion Hin|].
  simpl in H.
  destruct (check_composites_pair_compat ce (cp_composites (tu_cil hd))) as [[]|] eqn:Ep;
    [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst. exact Ep.
  - apply IH; assumption.
Qed.

Lemma check_imports_list_in : forall all_exps wl imps imp,
  check_imports_list all_exps wl imps = VOk tt ->
  In imp imps ->
  check_import_resolved all_exps wl imp = VOk tt.
Proof.
  induction imps as [|hd tl IH]; intros imp H Hin; [inversion Hin|].
  simpl in H.
  destruct (check_import_resolved all_exps wl hd) as [[]|] eqn:E; [|discriminate].
  destruct Hin as [Heq | Htl]; [subst; exact E | apply IH; assumption].
Qed.

Lemma check_all_imports_resolved_in : forall all_exps wl tus u imp,
  check_all_imports_resolved all_exps wl tus = VOk tt ->
  In u tus ->
  In imp (tu_imports u) ->
  check_import_resolved all_exps wl imp = VOk tt.
Proof.
  induction tus as [|hd tl IH]; intros u imp H Hin Himp; [inversion Hin|].
  simpl in H.
  destruct (check_imports_list all_exps wl (tu_imports hd)) as [[]|] eqn:E; [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst. eapply check_imports_list_in; eassumption.
  - eapply IH; eassumption.
Qed.

Theorem validate_multi_tu_checks_each_tu : forall wl tus u,
  validate_multi_tu wl tus = VOk tt ->
  In u tus ->
  validate_program (tu_cil u) (tu_clight u) = VOk tt.
Proof.
  intros wl tus u H Hin.
  destruct tus as [|u0 rest]; [unfold validate_multi_tu in H; discriminate|].
  unfold validate_multi_tu, vbind in H.
  destruct (check_all_tus_valid (cp_machdep (tu_cil u0)) (kp_target (tu_clight u0))
              (cp_main (tu_cil u0)) (u0 :: rest)) as [[]|] eqn:Ev; [|discriminate].
  eapply check_all_tus_valid_in in Ev; [|exact Hin].
  tauto.
Qed.

Theorem validate_multi_tu_no_dup_exports : forall wl tus u1 u2 s1 s2,
  validate_multi_tu wl tus = VOk tt ->
  In u1 tus -> In u2 tus ->
  In s1 (tu_exports u1) -> In s2 (tu_exports u2) ->
  ss_id s1 = ss_id s2 ->
  s1 = s2.
Proof.
  intros wl tus u1 u2 s1 s2 H Hu1 Hu2 Hs1 Hs2 Hid.
  destruct tus as [|u0 rest]; [unfold validate_multi_tu in H; discriminate|].
  unfold validate_multi_tu, vbind in H.
  destruct (check_all_tus_valid (cp_machdep (tu_cil u0)) (kp_target (tu_clight u0))
              (cp_main (tu_cil u0)) (u0 :: rest)) as [[]|]; [|discriminate].
  destruct (check_all_composites_compat (u0 :: rest)) as [[]|]; [|discriminate].
  destruct (check_no_dup_exports (flat_map tu_exports (u0 :: rest))) as [[]|] eqn:Hnd;
    [|discriminate].
  eapply check_no_dup_exports_unique; [exact Hnd | | | exact Hid].
  - apply in_flat_map. exists u1. split; assumption.
  - apply in_flat_map. exists u2. split; assumption.
Qed.

Theorem sym_sig_import_matches_export_spec : forall imp exp,
  sym_sig_import_matches_export imp exp = true ->
  ss_id imp = ss_id exp /\
  ss_is_func imp = ss_is_func exp /\
  ss_readonly imp = ss_readonly exp /\
  ss_volatile imp = ss_volatile exp /\
  (imp = exp \/
   (ss_is_func imp = false /\
    exists elem len vol,
      ss_type imp = BTarray elem 0 vol /\
      ss_type exp = BTarray elem len vol /\
      btype_complete_object elem = true /\
      len > 0)).
Proof.
  intros imp exp H. unfold sym_sig_import_matches_export in H.
  destruct (sym_sig_eqb imp exp) eqn:Eeq.
  - apply sym_sig_eqb_eq in Eeq. subst exp. repeat split; left; reflexivity.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    destruct (ss_type imp) as [| | | | | e1 n1 v1 | | |] eqn:Et1; try discriminate.
    destruct n1; try discriminate.
    destruct (ss_type exp) as [| | | | | e2 n2 v2 | | |] eqn:Et2; try discriminate.
    repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    repeat match goal with
    | H' : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H'
    | H' : negb _ = true |- _ => apply negb_true_iff in H'
    | H' : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H'
    | H' : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H'
    | H' : Z.gtb _ _ = true |- _ => apply Z.gtb_lt in H'
    end.
    subst.
    repeat split; try congruence.
    right. split; [assumption|].
    exists e2, n2, v2. repeat split; try assumption; lia.
Qed.

Theorem validate_multi_tu_resolves_imports : forall wl tus u imp,
  validate_multi_tu wl tus = VOk tt ->
  In u tus ->
  In imp (tu_imports u) ->
  (exists u_def exp, In u_def tus /\ In exp (tu_exports u_def) /\
                     sym_sig_import_matches_export imp exp = true) \/
  In imp wl.
Proof.
  intros wl tus u imp H Hu Himp.
  destruct tus as [|u0 rest]; [unfold validate_multi_tu in H; discriminate|].
  unfold validate_multi_tu, vbind in H.
  destruct (check_all_tus_valid (cp_machdep (tu_cil u0)) (kp_target (tu_clight u0))
              (cp_main (tu_cil u0)) (u0 :: rest)) as [[]|]; [|discriminate].
  destruct (check_all_composites_compat (u0 :: rest)) as [[]|]; [|discriminate].
  destruct (check_no_dup_exports (flat_map tu_exports (u0 :: rest))) as [[]|]; [|discriminate].
  pose proof (check_all_imports_resolved_in _ wl (u0 :: rest) u imp H Hu Himp) as Hres.
  unfold check_import_resolved in Hres.
  destruct (Z.gtb (ss_id imp) 0); [|discriminate].
  destruct (lookup_sym (flat_map tu_exports (u0 :: rest)) (ss_id imp)) as [exp|] eqn:Elu.
  - destruct (sym_sig_import_matches_export imp exp) eqn:Eeq; [|discriminate].
    apply lookup_sym_in in Elu. destruct Elu as [Hin _].
    apply in_flat_map in Hin. destruct Hin as [u_def [Hud Hexp]].
    left. exists u_def, exp. repeat split; assumption.
  - destruct (lookup_sym wl (ss_id imp)) as [w|] eqn:Ewl; [|discriminate].
    destruct (sym_sig_eqb imp w) eqn:Eeq; [|discriminate].
    apply sym_sig_eqb_eq in Eeq. subst w.
    apply lookup_sym_in in Ewl. destruct Ewl as [Hin _].
    right. exact Hin.
Qed.

(* ========================================================================= *)
(* 4. Direct CompCert 3.18 Linking & ClightBigstep Whole-Program Soundness   *)
(* ========================================================================= *)

Local Transparent
  Linking.Linker_def Linking.Linker_vardef Linking.Linker_varinit
  Linking.Linker_unit Linking.Linker_prog
  Ctypes.Linker_fundef Ctypes.Linker_types Ctypes.Linker_program
  Ctypes.Linker_composite_defs.

Definition to_compcert_member (f : field_desc) : Ctypes.member :=
  Ctypes.Member_plain (pos_of_z (fd_id f)) (to_ctype (fd_type f)).

Definition to_compcert_cdef (c : comp_desc) : Ctypes.composite_definition :=
  Ctypes.Composite (pos_of_z (cd_id c))
    (if cd_is_struct c then Ctypes.Struct else Ctypes.Union)
    (map to_compcert_member (cd_fields c))
    Ctypes.noattr.

(* CompCert Clight.program external-function signature derived from sym_sig *)
Definition compcert_ext_fundef (ext_name : Z -> String.string)
  (ext_sig : btype -> AST.signature) (s : sym_sig) : option (Ctypes.fundef Clight.function) :=
  match ss_type s with
  | BTfunction args res =>
      Some (Ctypes.External
              (AST.EF_external (ext_name (ss_id s)) (ext_sig (ss_type s)))
              (map to_ctype args)
              (to_ctype res)
              AST.cc_default)
  | _ => None
  end.

(* Structural alignment between a list of validated tu_units and a CompCert
   Clight program's AST definitions + composite type definitions.
   For separate-compilation linking (matching CompCert Cminor/RTL/Asm linking),
   `erase_gvar_info` erases `gvar_info : Ctypes.type` to `unit` so compatible
   `extern T arr[]` declarations link cleanly with complete `T arr[N]` definitions. *)
Definition clight_ast_prog := AST.program (Ctypes.fundef Clight.function) Ctypes.type.
Definition clight_erased_prog := AST.program (Ctypes.fundef Clight.function) unit.

Definition erase_globdef (gd : AST.globdef (Ctypes.fundef Clight.function) Ctypes.type)
  : AST.globdef (Ctypes.fundef Clight.function) unit :=
  match gd with
  | AST.Gfun f => AST.Gfun f
  | AST.Gvar v =>
      AST.Gvar (AST.mkglobvar tt v.(AST.gvar_init) v.(AST.gvar_readonly) v.(AST.gvar_volatile))
  end.

Definition erase_gvar_info (p : clight_ast_prog) : clight_erased_prog :=
  {| AST.prog_defs := map (fun kv => (fst kv, erase_globdef (snd kv))) p.(AST.prog_defs);
     AST.prog_public := p.(AST.prog_public);
     AST.prog_main := p.(AST.prog_main) |}.

Lemma of_list_map_val_aux :
  forall {A B : Type} (f : A -> B) (l : list (AST.ident * A))
         (m1 : Maps.PTree.t A) (m2 : Maps.PTree.t B),
  (forall id, m2!id = option_map f (m1!id)) ->
  forall id,
    (fold_left (fun m p => Maps.PTree.set (fst p) (snd p) m)
       (map (fun kv => (fst kv, f (snd kv))) l) m2)!id =
    option_map f ((fold_left (fun m p => Maps.PTree.set (fst p) (snd p) m) l m1)!id).
Proof.
  intros A B f.
  induction l as [|[k v] tl IH]; intros m1 m2 Hm id; simpl; [apply Hm|].
  apply IH. intro id0. rewrite !Maps.PTree.gsspec.
  destruct (Coqlib.peq id0 k); [reflexivity | apply Hm].
Qed.

Lemma prog_defmap_erase_gvar_info : forall p id,
  (AST.prog_defmap (erase_gvar_info p))!id =
  option_map erase_globdef ((AST.prog_defmap p)!id).
Proof.
  intros p id. unfold AST.prog_defmap, Maps.PTree_Properties.of_list, erase_gvar_info. simpl.
  apply of_list_map_val_aux. intro id0. rewrite !Maps.PTree.gempty. reflexivity.
Qed.

Definition clight_prog_matches_tus
  (ext_name : Z -> String.string)
  (ext_sig : btype -> AST.signature)
  (tus : list tu_unit)
  (p : clight_ast_prog)
  (typs : list Ctypes.composite_definition) : Prop :=
  (forall u, In u tus -> p.(AST.prog_main) = pos_of_z (cp_main (tu_cil u))) /\
  (forall cd, In cd typs ->
    exists u c,
      In u tus /\
      In c (cp_composites (tu_cil u)) /\
      Ctypes.name_composite_def cd = pos_of_z (cd_id c) /\
      cd = to_compcert_cdef c) /\
  (forall id gd,
    (AST.prog_defmap p)!id = Some gd ->
    In id p.(AST.prog_public) /\
    match gd with
    | AST.Gfun (Ctypes.Internal _) =>
        exists u s,
          In u tus /\ In s (tu_exports u) /\
          ss_id s = Z.pos id /\ ss_is_func s = true
    | AST.Gfun (Ctypes.External ef targs tres cc) =>
        exists u s,
          In u tus /\ In s (tu_imports u) /\
          ss_id s = Z.pos id /\ ss_is_func s = true /\
          compcert_ext_fundef ext_name ext_sig s =
            Some (Ctypes.External ef targs tres cc)
    | AST.Gvar v =>
        match AST.gvar_init v with
        | nil =>
            exists u s,
              In u tus /\ In s (tu_imports u) /\
              ss_id s = Z.pos id /\ ss_is_func s = false /\
              AST.gvar_info v = to_ctype (ss_type s) /\
              AST.gvar_readonly v = ss_readonly s /\
              AST.gvar_volatile v = ss_volatile s
        | _ :: _ =>
            exists u s,
              In u tus /\ In s (tu_exports u) /\
              ss_id s = Z.pos id /\ ss_is_func s = false /\
              AST.gvar_info v = to_ctype (ss_type s) /\
              AST.gvar_readonly v = ss_readonly s /\
              AST.gvar_volatile v = ss_volatile s
        end
    end).

Definition clight_erased_prog_matches_tus
  (ext_name : Z -> String.string)
  (ext_sig : btype -> AST.signature)
  (tus : list tu_unit)
  (p : clight_erased_prog)
  (typs : list Ctypes.composite_definition) : Prop :=
  (forall u, In u tus -> p.(AST.prog_main) = pos_of_z (cp_main (tu_cil u))) /\
  (forall cd, In cd typs ->
    exists u c,
      In u tus /\
      In c (cp_composites (tu_cil u)) /\
      Ctypes.name_composite_def cd = pos_of_z (cd_id c) /\
      cd = to_compcert_cdef c) /\
  (forall id gd,
    (AST.prog_defmap p)!id = Some gd ->
    In id p.(AST.prog_public) /\
    match gd with
    | AST.Gfun (Ctypes.Internal _) =>
        exists u s,
          In u tus /\ In s (tu_exports u) /\
          ss_id s = Z.pos id /\ ss_is_func s = true
    | AST.Gfun (Ctypes.External ef targs tres cc) =>
        exists u s,
          In u tus /\ In s (tu_imports u) /\
          ss_id s = Z.pos id /\ ss_is_func s = true /\
          compcert_ext_fundef ext_name ext_sig s =
            Some (Ctypes.External ef targs tres cc)
    | AST.Gvar v =>
        match AST.gvar_init v with
        | nil =>
            exists u s,
              In u tus /\ In s (tu_imports u) /\
              ss_id s = Z.pos id /\ ss_is_func s = false /\
              AST.gvar_readonly v = ss_readonly s /\
              AST.gvar_volatile v = ss_volatile s
        | _ :: _ =>
            exists u s,
              In u tus /\ In s (tu_exports u) /\
              ss_id s = Z.pos id /\ ss_is_func s = false /\
              AST.gvar_readonly v = ss_readonly s /\
              AST.gvar_volatile v = ss_volatile s
        end
    end).

Lemma clight_prog_matches_erased : forall ext_name ext_sig tus p typs,
  clight_prog_matches_tus ext_name ext_sig tus p typs ->
  clight_erased_prog_matches_tus ext_name ext_sig tus (erase_gvar_info p) typs.
Proof.
  intros ext_name ext_sig tus p typs [Hm [Hc Hd]].
  split; [exact Hm | split; [exact Hc|]].
  intros id gd Hget. rewrite prog_defmap_erase_gvar_info in Hget.
  destruct ((AST.prog_defmap p)!id) as [gd0|] eqn:Eg0; [|discriminate].
  simpl in Hget. inversion Hget; subst gd.
  destruct (Hd id gd0 Eg0) as [Hpub Hmatch].
  split; [exact Hpub|].
  destruct gd0 as [[f | ef ta tr cc] | v]; simpl in *; try exact Hmatch.
  destruct (AST.gvar_init v); destruct Hmatch as [u [s [Hu [Hs [Hid [Hfn [_ [Hro Hvo]]]]]]]];
    exists u, s; repeat split; assumption.
Qed.

(* Helper: pairwise composite compatibility extracted from check_all_composites_compat *)
Lemma all_composites_compat_any_pair : forall tus u1 u2 c1 c2,
  (forall u, In u tus -> no_dup_comp_ids (cp_composites (tu_cil u)) = true) ->
  check_all_composites_compat tus = VOk tt ->
  In u1 tus -> In u2 tus ->
  In c1 (cp_composites (tu_cil u1)) ->
  In c2 (cp_composites (tu_cil u2)) ->
  cd_id c1 = cd_id c2 ->
  c1 = c2.
Proof.
  induction tus as [|hd tl IH]; intros u1 u2 c1 c2 Hnd Hchk Hu1 Hu2 Hc1 Hc2 Hid;
    [inversion Hu1|].
  simpl in Hchk.
  destruct (check_composites_against_rest (cp_composites (tu_cil hd)) tl) as [[]|] eqn:Er;
    [|discriminate].
  simpl in Hchk.
  destruct Hu1 as [E1 | Htl1]; destruct Hu2 as [E2 | Htl2]; subst.
  - pose proof (Hnd _ (or_introl eq_refl)) as Hnd1.
    pose proof (lookup_comp_in_unique _ c1 Hnd1 Hc1) as Hl1.
    pose proof (lookup_comp_in_unique _ c2 Hnd1 Hc2) as Hl2.
    rewrite Hid in Hl1. rewrite Hl1 in Hl2. inversion Hl2. reflexivity.
  - pose proof (check_composites_against_rest_in _ _ u2 Er Htl2) as Hp.
    pose proof (Hnd u2 (or_intror Htl2)) as Hnd2.
    pose proof (lookup_comp_in_unique _ c2 Hnd2 Hc2) as Hl2.
    rewrite <- Hid in Hl2.
    eapply check_composites_pair_compat_sound; eassumption.
  - pose proof (check_composites_against_rest_in _ _ u1 Er Htl1) as Hp.
    pose proof (Hnd u1 (or_intror Htl1)) as Hnd1.
    pose proof (lookup_comp_in_unique _ c1 Hnd1 Hc1) as Hl1.
    rewrite Hid in Hl1.
    symmetry. eapply check_composites_pair_compat_sound; eassumption.
  - eapply IH; [intros u Hu; apply Hnd; right; exact Hu | exact Hchk | exact Htl1 | exact Htl2 | exact Hc1 | exact Hc2 | exact Hid].
Qed.

Lemma validate_program_no_dup_comps : forall cp kp,
  validate_program cp kp = VOk tt ->
  no_dup_comp_ids (cp_composites cp) = true /\
  (forall c, In c (cp_composites cp) -> cd_id c > 0).
Proof.
  intros cp kp H.
  unfold validate_program in H.
  destruct (check_machdep _ _) as [[]|]; [|discriminate].
  simpl in H.
  destruct (check_composite_env_list (cp_composites cp) (kp_composites kp)) as [[]|] eqn:Ece;
    [|discriminate].
  unfold check_composite_env_list in Ece.
  destruct (no_dup_comp_ids (cp_composites cp)) eqn:Hnd; [|discriminate].
  simpl in Ece.
  split; [reflexivity|].
  clear Hnd H.
  intros c Hin.
  revert Ece Hin. generalize (kp_composites kp).
  induction (cp_composites cp) as [|hd tl IH]; intros ce2 Ece Hin; [inversion Hin|].
  destruct ce2 as [|hd2 tl2]; [simpl in Ece; discriminate|].
  simpl in Ece. unfold vbind in Ece.
  destruct (check_composite_pair hd hd2) as [[]|] eqn:Ep; [|discriminate].
  destruct Hin as [Heq | Htl].
  - subst c. unfold check_composite_pair in Ep.
    destruct (cd_packed hd || cd_packed hd2); [discriminate|].
    destruct (Z.gtb (cd_id hd) 0 && Z.eqb (cd_id hd) (cd_id hd2)) eqn:Eid; [|discriminate].
    apply andb_true_iff in Eid. destruct Eid as [Hgt _].
    apply Z.gtb_lt in Hgt. lia.
  - eapply IH; [exact Ece | exact Htl].
Qed.

Lemma check_no_dup_exports_disjoint_app : forall l1 l2 s1 s2,
  check_no_dup_exports (l1 ++ l2) = VOk tt ->
  In s1 l1 -> In s2 l2 -> ss_id s1 = ss_id s2 -> False.
Proof.
  induction l1 as [|hd tl IH]; intros l2 s1 s2 Hnd Hin1 Hin2 Hid; [inversion Hin1|].
  simpl in Hnd.
  destruct (Z.gtb (ss_id hd) 0); [|discriminate].
  destruct (lookup_sym (tl ++ l2) (ss_id hd)) eqn:Elu; [discriminate|].
  destruct Hin1 as [Heq | Htl].
  - subst.
    assert (Hin_app : In s2 (tl ++ l2)) by (apply in_or_app; right; exact Hin2).
    destruct (in_lookup_sym (tl ++ l2) s2 Hin_app) as [s' [Hlu' _]].
    rewrite <- Hid in Hlu'. rewrite Elu in Hlu'. discriminate.
  - eapply IH; [exact Hnd | exact Htl | exact Hin2 | exact Hid].
Qed.

Lemma import_matches_unique_attrs : forall all_exps wl tus1 tus2 u1 u2 s1 s2,
  check_no_dup_exports all_exps = VOk tt ->
  check_all_imports_resolved all_exps wl tus1 = VOk tt ->
  check_all_imports_resolved all_exps wl tus2 = VOk tt ->
  In u1 tus1 -> In u2 tus2 ->
  In s1 (tu_imports u1) -> In s2 (tu_imports u2) ->
  ss_id s1 = ss_id s2 ->
  ss_is_func s1 = ss_is_func s2 /\
  ss_readonly s1 = ss_readonly s2 /\
  ss_volatile s1 = ss_volatile s2 /\
  (ss_is_func s1 = true -> s1 = s2).
Proof.
  intros all_exps wl tus1 tus2 u1 u2 s1 s2 Hnd Himp1 Himp2 Hu1 Hu2 Hs1 Hs2 Hid.
  pose proof (check_all_imports_resolved_in all_exps wl tus1 u1 s1 Himp1 Hu1 Hs1) as Hr1.
  pose proof (check_all_imports_resolved_in all_exps wl tus2 u2 s2 Himp2 Hu2 Hs2) as Hr2.
  unfold check_import_resolved in Hr1, Hr2.
  destruct (Z.gtb (ss_id s1) 0); [|discriminate].
  destruct (Z.gtb (ss_id s2) 0); [|discriminate].
  rewrite Hid in Hr1.
  destruct (lookup_sym all_exps (ss_id s2)) as [exp|].
  - destruct (sym_sig_import_matches_export s1 exp) eqn:E1; [|discriminate].
    destruct (sym_sig_import_matches_export s2 exp) eqn:E2; [|discriminate].
    apply sym_sig_import_matches_export_spec in E1.
    apply sym_sig_import_matches_export_spec in E2.
    destruct E1 as [_ [Hf1 [Hr1' [Hv1 Hc1]]]].
    destruct E2 as [_ [Hf2 [Hr2' [Hv2 Hc2]]]].
    repeat split; try congruence.
    intro Hfn.
    destruct Hc1 as [He1 | [Hnf1 _]]; [|congruence].
    destruct Hc2 as [He2 | [Hnf2 _]]; [congruence | congruence].
  - destruct (lookup_sym wl (ss_id s2)) as [w|]; [|discriminate].
    destruct (sym_sig_eqb s1 w) eqn:E1; [|discriminate].
    destruct (sym_sig_eqb s2 w) eqn:E2; [|discriminate].
    apply sym_sig_eqb_eq in E1. apply sym_sig_eqb_eq in E2.
    subst. repeat split; reflexivity.
Qed.

Lemma import_matches_export_attrs : forall all_exps wl tus1 u1 s_imp s_exp,
  check_no_dup_exports all_exps = VOk tt ->
  check_all_imports_resolved all_exps wl tus1 = VOk tt ->
  In u1 tus1 -> In s_imp (tu_imports u1) ->
  In s_exp all_exps -> ss_id s_imp = ss_id s_exp ->
  ss_is_func s_imp = ss_is_func s_exp /\
  ss_readonly s_imp = ss_readonly s_exp /\
  ss_volatile s_imp = ss_volatile s_exp.
Proof.
  intros all_exps wl tus1 u1 s_imp s_exp Hnd Himp Hu1 Hs_imp Hexp Hid.
  pose proof (check_all_imports_resolved_in all_exps wl tus1 u1 s_imp Himp Hu1 Hs_imp) as Hr.
  unfold check_import_resolved in Hr.
  destruct (Z.gtb (ss_id s_imp) 0); [|discriminate].
  pose proof (check_no_dup_exports_lookup all_exps s_exp Hnd Hexp) as Hlu.
  rewrite Hid in Hr. rewrite Hlu in Hr.
  destruct (sym_sig_import_matches_export s_imp s_exp) eqn:Eeq; [|discriminate].
  apply sym_sig_import_matches_export_spec in Eeq. tauto.
Qed.

Lemma link_composite_defs_succeeds : forall l1 l2,
  (forall cd1 cd2, In cd1 l1 -> In cd2 l2 ->
    Ctypes.name_composite_def cd1 = Ctypes.name_composite_def cd2 -> cd1 = cd2) ->
  exists l, Linking.link l1 l2 = Some l /\ (forall x, In x l <-> In x l1 \/ In x l2).
Proof.
  intros l1 l2 Hcompat.
  assert (Hfa : forallb (Ctypes.check_compat_composite l2) l1 = true).
  { apply forallb_forall. intros cd1 Hin1.
    unfold Ctypes.check_compat_composite.
    apply forallb_forall. intros cd2 Hin2.
    destruct (AST.ident_eq (Ctypes.name_composite_def cd2) (Ctypes.name_composite_def cd1)) as [Heq|Hne].
    - assert (Hcd : cd1 = cd2) by (apply Hcompat; [exact Hin1 | exact Hin2 | symmetry; exact Heq]).
      subst cd2. unfold Coqlib.proj_sumbool.
      destruct (Ctypes.composite_def_eq cd1 cd1); [reflexivity | contradiction].
    - reflexivity. }
  exists (l1 ++ Ctypes.filter_redefs l1 l2).
  assert (Hlink : Ctypes.link_composite_defs l1 l2 = Some (l1 ++ Ctypes.filter_redefs l1 l2)).
  { unfold Ctypes.link_composite_defs. rewrite Hfa. reflexivity. }
  split.
  - exact Hlink.
  - apply Ctypes.link_composite_def_inv in Hlink. tauto.
Qed.

Lemma check_all_tus_valid_split : forall md0 cfg0 main0 l1 l2,
  check_all_tus_valid md0 cfg0 main0 (l1 ++ l2) = VOk tt ->
  check_all_tus_valid md0 cfg0 main0 l1 = VOk tt /\
  check_all_tus_valid md0 cfg0 main0 l2 = VOk tt.
Proof.
  induction l1 as [|hd tl IH]; intros l2 H; simpl in *.
  - split; [reflexivity | exact H].
  - destruct (cil_machdep_eqb _ _) eqn:E1; [|discriminate].
    destruct (compcert_target_cfg_eqb _ _) eqn:E2; [|discriminate].
    destruct (Z.eqb _ _) eqn:E3; [|discriminate].
    destruct (validate_program _ _) as [[]|] eqn:E4; [|discriminate].
    destruct (check_exports_match_tu _ _) as [[]|] eqn:E5; [|discriminate].
    apply IH in H. destruct H as [Hl1 Hl2].
    split; [exact Hl1 | exact Hl2].
Qed.

Lemma check_all_imports_resolved_split : forall all_exps wl l1 l2,
  check_all_imports_resolved all_exps wl (l1 ++ l2) = VOk tt ->
  check_all_imports_resolved all_exps wl l1 = VOk tt /\
  check_all_imports_resolved all_exps wl l2 = VOk tt.
Proof.
  induction l1 as [|hd tl IH]; intros l2 H; simpl in *.
  - split; [reflexivity | exact H].
  - destruct (check_imports_list all_exps wl (tu_imports hd)) as [[]|] eqn:E; [|discriminate].
    apply IH in H. destruct H as [Hl1 Hl2].
    split; [exact Hl1 | exact Hl2].
Qed.

Lemma link_varinit_nil_l : forall l, Linking.link_varinit nil l = Some l.
Proof.
  intro l. reflexivity.
Qed.

Lemma link_varinit_nil_r : forall l, Linking.link_varinit l nil = Some l.
Proof.
  intros [|x [|y tl]]; try destruct x; reflexivity.
Qed.

(* Binary CompCert Linking.link_prog + Ctypes.link_composite_defs soundness *)
Lemma link_two_tu_groups_sound :
  forall ext_name ext_sig wl all_tus tus1 tus2 p1 typs1 p2 typs2,
  validate_multi_tu wl all_tus = VOk tt ->
  (forall u, In u tus1 -> In u all_tus) ->
  (forall u, In u tus2 -> In u all_tus) ->
  (forall u1 u2 s1 s2,
    In u1 tus1 -> In u2 tus2 ->
    In s1 (tu_exports u1) -> In s2 (tu_exports u2) ->
    ss_id s1 = ss_id s2 -> False) ->
  tus1 <> nil -> tus2 <> nil ->
  clight_erased_prog_matches_tus ext_name ext_sig tus1 p1 typs1 ->
  clight_erased_prog_matches_tus ext_name ext_sig tus2 p2 typs2 ->
  exists p12 typs12,
    Linking.link p1 p2 = Some p12 /\
    Linking.link typs1 typs2 = Some typs12 /\
    clight_erased_prog_matches_tus ext_name ext_sig (tus1 ++ tus2) p12 typs12.
Proof.
  intros ext_name ext_sig wl all_tus tus1 tus2 p1 typs1 p2 typs2
         Hval Hsub1 Hsub2 Hdisj Hne1 Hne2 [Hm1 [Hc1 Hd1]] [Hm2 [Hc2 Hd2]].
  destruct all_tus as [|u0 rest]; [unfold validate_multi_tu in Hval; discriminate|].
  unfold validate_multi_tu, vbind in Hval.
  destruct (check_all_tus_valid (cp_machdep (tu_cil u0)) (kp_target (tu_clight u0))
              (cp_main (tu_cil u0)) (u0 :: rest)) as [[]|] eqn:Hall_v; [|discriminate].
  destruct (check_all_composites_compat (u0 :: rest)) as [[]|] eqn:Hall_c; [|discriminate].
  destruct (check_no_dup_exports (flat_map tu_exports (u0 :: rest))) as [[]|] eqn:Hall_nd; [|discriminate].
  pose proof Hval as Hall_imp.
  set (all_exps := flat_map tu_exports (u0 :: rest)) in *.
  assert (Hnd_all : forall u, In u (u0 :: rest) ->
            no_dup_comp_ids (cp_composites (tu_cil u)) = true /\
            (forall c, In c (cp_composites (tu_cil u)) -> cd_id c > 0)).
  { intros u Hu.
    pose proof (check_all_tus_valid_in _ _ _ _ u Hall_v Hu) as [_ [_ [_ [Hvp _]]]].
    apply validate_program_no_dup_comps in Hvp. exact Hvp. }
  assert (Himp1 : check_all_imports_resolved all_exps wl tus1 = VOk tt).
  { clear - Hall_imp Hsub1. induction tus1 as [|h t IH]; simpl; [reflexivity|].
    assert (Hh : In h (u0 :: rest)) by (apply Hsub1; left; reflexivity).
    assert (Hih : check_all_imports_resolved all_exps wl t = VOk tt)
      by (apply IH; intros u Hu; apply Hsub1; right; exact Hu).
    assert (Hlst : check_imports_list all_exps wl (tu_imports h) = VOk tt).
    { clear - Hall_imp Hh.
      assert (Hrest : forall y, In y (tu_imports h) -> check_import_resolved all_exps wl y = VOk tt).
      { intros y Hy. eapply check_all_imports_resolved_in; eassumption. }
      clear - Hrest. induction (tu_imports h) as [|a b IHb]; simpl; [reflexivity|].
      rewrite (Hrest a (or_introl eq_refl)). simpl. apply IHb. intros y Hy. apply Hrest; right; exact Hy. }
    rewrite Hlst. simpl. exact Hih. }
  assert (Himp2 : check_all_imports_resolved all_exps wl tus2 = VOk tt).
  { clear - Hall_imp Hsub2. induction tus2 as [|h t IH]; simpl; [reflexivity|].
    assert (Hh : In h (u0 :: rest)) by (apply Hsub2; left; reflexivity).
    assert (Hih : check_all_imports_resolved all_exps wl t = VOk tt)
      by (apply IH; intros u Hu; apply Hsub2; right; exact Hu).
    assert (Hlst : check_imports_list all_exps wl (tu_imports h) = VOk tt).
    { clear - Hall_imp Hh.
      assert (Hrest : forall y, In y (tu_imports h) -> check_import_resolved all_exps wl y = VOk tt).
      { intros y Hy. eapply check_all_imports_resolved_in; eassumption. }
      clear - Hrest. induction (tu_imports h) as [|a b IHb]; simpl; [reflexivity|].
      rewrite (Hrest a (or_introl eq_refl)). simpl. apply IHb. intros y Hy. apply Hrest; right; exact Hy. }
    rewrite Hlst. simpl. exact Hih. }
  (* 1. Main agrees *)
  assert (Hmain_eq : AST.prog_main p1 = AST.prog_main p2).
  { assert (Hex1 : exists a1, In a1 tus1).
    { clear - Hne1. destruct tus1 as [|a1 r1]; [contradiction | exists a1; left; reflexivity]. }
    assert (Hex2 : exists a2, In a2 tus2).
    { clear - Hne2. destruct tus2 as [|a2 r2]; [contradiction | exists a2; left; reflexivity]. }
    destruct Hex1 as [a1 Ha1]; destruct Hex2 as [a2 Ha2].
    rewrite (Hm1 a1 Ha1).
    rewrite (Hm2 a2 Ha2).
    pose proof (check_all_tus_valid_in _ _ _ _ a1 Hall_v (Hsub1 a1 Ha1)) as [_ [_ [Hma1 _]]].
    pose proof (check_all_tus_valid_in _ _ _ _ a2 Hall_v (Hsub2 a2 Ha2)) as [_ [_ [Hma2 _]]].
    congruence. }
  (* 2. Composite defs link *)
  assert (Hcomp_link : exists typs,
    Linking.link typs1 typs2 = Some typs /\
    (forall x, In x typs <-> In x typs1 \/ In x typs2)).
  { apply link_composite_defs_succeeds.
    intros cd1 cd2 Hin1 Hin2 Hnm.
    destruct (Hc1 cd1 Hin1) as [u1 [c1 [Hu1 [Hinc1 [Hnm1 Hcd1]]]]].
    destruct (Hc2 cd2 Hin2) as [u2 [c2 [Hu2 [Hinc2 [Hnm2 Hcd2]]]]].
    assert (Hid_eq : cd_id c1 = cd_id c2).
    { apply pos_of_z_inj.
      - destruct (Hnd_all u1 (Hsub1 u1 Hu1)) as [_ Hpos1]. apply Hpos1. exact Hinc1.
      - destruct (Hnd_all u2 (Hsub2 u2 Hu2)) as [_ Hpos2]. apply Hpos2. exact Hinc2.
      - congruence. }
    assert (Hc_eq : c1 = c2).
    { eapply all_composites_compat_any_pair with (tus := u0 :: rest);
        [intros u Hu; destruct (Hnd_all u Hu) as [Hndu _]; exact Hndu
        | exact Hall_c
        | apply Hsub1; exact Hu1
        | apply Hsub2; exact Hu2
        | exact Hinc1
        | exact Hinc2
        | exact Hid_eq]. }
    subst. reflexivity. }
  destruct Hcomp_link as [typs [Htyps_link Htyps_in]].
  (* 3. Program definitions link via Linking.link_prog_succeeds *)
  assert (Hdefs_compat : forall id gd1 gd2,
    (AST.prog_defmap p1)!id = Some gd1 ->
    (AST.prog_defmap p2)!id = Some gd2 ->
    In id (AST.prog_public p1) /\
    In id (AST.prog_public p2) /\
    Linking.link gd1 gd2 <> None).
  { intros id gd1 gd2 Hg1 Hg2.
    destruct (Hd1 id gd1 Hg1) as [Hpub1 Hgd1].
    destruct (Hd2 id gd2 Hg2) as [Hpub2 Hgd2].
    split; [exact Hpub1 | split; [exact Hpub2 |]].
    destruct gd1 as [fd1 | v1]; destruct gd2 as [fd2 | v2].
    - (* Gfun / Gfun *)
      destruct fd1 as [f1 | ef1 ta1 tr1 cc1]; destruct fd2 as [f2 | ef2 ta2 tr2 cc2].
      + (* Internal / Internal -> impossible by Hdisj *)
        destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 _]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 _]]]]].
        exfalso. eapply Hdisj; [exact Hu1 | exact Hu2 | exact Hs1 | exact Hs2 | congruence].
      + (* Internal / External -> EF_external succeeds! *)
        destruct Hgd2 as [u2 [s2 [_ [_ [_ [_ Hext2]]]]]].
        unfold compcert_ext_fundef in Hext2.
        destruct (ss_type s2); try discriminate.
        inversion Hext2; subst.
        cbn. unfold Ctypes.link_fundef. discriminate.
      + (* External / Internal -> EF_external succeeds! *)
        destruct Hgd1 as [u1 [s1 [_ [_ [_ [_ Hext1]]]]]].
        unfold compcert_ext_fundef in Hext1.
        destruct (ss_type s1); try discriminate.
        inversion Hext1; subst.
        cbn. unfold Ctypes.link_fundef. discriminate.
      + (* External / External -> identical sigs *)
        destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 Hext1]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [_ Hext2]]]]]].
        pose proof (import_matches_unique_attrs all_exps wl tus1 tus2 u1 u2 s1 s2
                      Hall_nd Himp1 Himp2 Hu1 Hu2 Hs1 Hs2 ltac:(congruence)) as [_ [_ [_ Hfn_eq]]].
        specialize (Hfn_eq Hfn1). subst s2. rewrite Hext1 in Hext2. inversion Hext2; subst.
        cbn. unfold Ctypes.link_fundef, Coqlib.proj_sumbool.
        rewrite !Coqlib.dec_eq_true. simpl. discriminate.
    - (* Gfun / Gvar -> impossible because ss_is_func differs *)
      exfalso.
      destruct fd1 as [f1 | ef1 ta1 tr1 cc1]; destruct (AST.gvar_init v2) eqn:Ei2.
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 Hfn1]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [Hfn2 _]]]]]].
        assert (Hexp1 : In s1 all_exps) by (apply in_flat_map; exists u1; split; [apply Hsub1; exact Hu1 | exact Hs1]).
        pose proof (import_matches_export_attrs all_exps wl tus2 u2 s2 s1 Hall_nd Himp2 Hu2 Hs2 Hexp1 ltac:(congruence)) as [Hfeq _].
        congruence.
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 Hfn1]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [Hfn2 _]]]]]].
        eapply Hdisj; [exact Hu1 | exact Hu2 | exact Hs1 | exact Hs2 | congruence].
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 _]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [Hfn2 _]]]]]].
        pose proof (import_matches_unique_attrs all_exps wl tus1 tus2 u1 u2 s1 s2
                      Hall_nd Himp1 Himp2 Hu1 Hu2 Hs1 Hs2 ltac:(congruence)) as [Hfeq _].
        congruence.
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 _]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [Hfn2 _]]]]]].
        assert (Hexp2 : In s2 all_exps) by (apply in_flat_map; exists u2; split; [apply Hsub2; exact Hu2 | exact Hs2]).
        pose proof (import_matches_export_attrs all_exps wl tus1 u1 s1 s2 Hall_nd Himp1 Hu1 Hs1 Hexp2 ltac:(congruence)) as [Hfeq _].
        congruence.
    - (* Gvar / Gfun -> symmetric impossible *)
      exfalso.
      destruct (AST.gvar_init v1) eqn:Ei1; destruct fd2 as [f2 | ef2 ta2 tr2 cc2].
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 _]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 Hfn2]]]]].
        assert (Hexp2 : In s2 all_exps) by (apply in_flat_map; exists u2; split; [apply Hsub2; exact Hu2 | exact Hs2]).
        pose proof (import_matches_export_attrs all_exps wl tus1 u1 s1 s2 Hall_nd Himp1 Hu1 Hs1 Hexp2 ltac:(congruence)) as [Hfeq _].
        congruence.
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 _]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [Hfn2 _]]]]]].
        pose proof (import_matches_unique_attrs all_exps wl tus1 tus2 u1 u2 s1 s2
                      Hall_nd Himp1 Himp2 Hu1 Hu2 Hs1 Hs2 ltac:(congruence)) as [Hfeq _].
        congruence.
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 _]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 Hfn2]]]]].
        eapply Hdisj; [exact Hu1 | exact Hu2 | exact Hs1 | exact Hs2 | congruence].
      + destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [Hfn1 _]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [Hfn2 _]]]]]].
        assert (Hexp1 : In s1 all_exps) by (apply in_flat_map; exists u1; split; [apply Hsub1; exact Hu1 | exact Hs1]).
        pose proof (import_matches_export_attrs all_exps wl tus2 u2 s2 s1 Hall_nd Himp2 Hu2 Hs2 Hexp1 ltac:(congruence)) as [Hfeq _].
        congruence.
    - (* Gvar / Gvar *)
      destruct (AST.gvar_init v1) eqn:Ei1; destruct (AST.gvar_init v2) eqn:Ei2.
      + (* extern / extern *)
        destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [_ [Hro1 Hvo1]]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [_ [Hro2 Hvo2]]]]]]].
        pose proof (import_matches_unique_attrs all_exps wl tus1 tus2 u1 u2 s1 s2
                      Hall_nd Himp1 Himp2 Hu1 Hu2 Hs1 Hs2 ltac:(congruence)) as [_ [Hro [Hvo _]]].
        cbn. unfold Linking.link_vardef, Linking.link_varinit.
        rewrite Ei1, Ei2. simpl.
        rewrite Hro1, Hro2, Hvo1, Hvo2, Hro, Hvo, !Bool.eqb_reflx. simpl.
        discriminate.
      + (* extern / strong def *)
        destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [_ [Hro1 Hvo1]]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [_ [Hro2 Hvo2]]]]]]].
        assert (Hexp2 : In s2 all_exps) by (apply in_flat_map; exists u2; split; [apply Hsub2; exact Hu2 | exact Hs2]).
        pose proof (import_matches_export_attrs all_exps wl tus1 u1 s1 s2 Hall_nd Himp1 Hu1 Hs1 Hexp2 ltac:(congruence)) as [_ [Hro Hvo]].
        cbn. unfold Linking.link_vardef.
        rewrite Ei1, Ei2, link_varinit_nil_l. simpl.
        rewrite Hro1, Hro2, Hvo1, Hvo2, Hro, Hvo, !Bool.eqb_reflx. simpl.
        discriminate.
      + (* strong def / extern *)
        destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 [_ [Hro1 Hvo1]]]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 [_ [Hro2 Hvo2]]]]]]].
        assert (Hexp1 : In s1 all_exps) by (apply in_flat_map; exists u1; split; [apply Hsub1; exact Hu1 | exact Hs1]).
        pose proof (import_matches_export_attrs all_exps wl tus2 u2 s2 s1 Hall_nd Himp2 Hu2 Hs2 Hexp1 ltac:(congruence)) as [_ [Hro Hvo]].
        cbn. unfold Linking.link_vardef.
        rewrite Ei1, Ei2, link_varinit_nil_r. simpl.
        rewrite Hro1, Hro2, Hvo1, Hvo2, Hro, Hvo, !Bool.eqb_reflx. simpl.
        discriminate.
      + (* strong def / strong def -> impossible by Hdisj *)
        destruct Hgd1 as [u1 [s1 [Hu1 [Hs1 [Hid1 _]]]]].
        destruct Hgd2 as [u2 [s2 [Hu2 [Hs2 [Hid2 _]]]]].
        exfalso. eapply Hdisj; [exact Hu1 | exact Hu2 | exact Hs1 | exact Hs2 | congruence]. }
  pose proof (Linking.link_prog_succeeds p1 p2 Hmain_eq Hdefs_compat) as Hlp.
  set (p12 := {| AST.prog_main := AST.prog_main p1;
                 AST.prog_public := AST.prog_public p1 ++ AST.prog_public p2;
                 AST.prog_defs := Maps.PTree.elements
                   (Maps.PTree.combine Linking.link_prog_merge
                      (AST.prog_defmap p1) (AST.prog_defmap p2)) |}).
  assert (Hdm12 : forall id, (AST.prog_defmap p12)!id =
      (Maps.PTree.combine Linking.link_prog_merge
        (AST.prog_defmap p1) (AST.prog_defmap p2))!id).
  { intro id. apply Linking.prog_defmap_elements. }
  assert (Hm12 : AST.prog_main p12 = AST.prog_main p1) by reflexivity.
  assert (Hpub12 : AST.prog_public p12 = AST.prog_public p1 ++ AST.prog_public p2) by reflexivity.
  exists p12, typs. split; [exact Hlp | split; [exact Htyps_link|]].
  unfold clight_erased_prog_matches_tus. split; [|split].
  - intros u Hu. rewrite Hm12.
    apply in_app_iff in Hu. destruct Hu as [Hu1 | Hu2].
    + apply Hm1; exact Hu1.
    + rewrite Hmain_eq. apply Hm2; exact Hu2.
  - intros cd Hcd. apply Htyps_in in Hcd.
    destruct Hcd as [Hcd1 | Hcd2].
    + destruct (Hc1 cd Hcd1) as [u [c [Hu [Hc [Hnm Heq]]]]].
      exists u, c. repeat split; try assumption. apply in_or_app; left; exact Hu.
    + destruct (Hc2 cd Hcd2) as [u [c [Hu [Hc [Hnm Heq]]]]].
      exists u, c. repeat split; try assumption. apply in_or_app; right; exact Hu.
  - intros sym gd Hgd.
    rewrite Hdm12 in Hgd. rewrite Maps.PTree.gcombine in Hgd by reflexivity.
    unfold Linking.link_prog_merge in Hgd.
    destruct ((AST.prog_defmap p1)!sym) as [gd1|] eqn:Eg1;
    destruct ((AST.prog_defmap p2)!sym) as [gd2|] eqn:Eg2; try discriminate.
    + (* Shared symbol: link gd1 gd2 = Some gd *)
      destruct (Hd1 sym gd1 Eg1) as [Hp1 H1].
      destruct (Hd2 sym gd2 Eg2) as [Hp2 H2].
      split; [rewrite Hpub12; apply in_or_app; left; exact Hp1|].
      destruct gd1 as [fd1 | v1]; destruct gd2 as [fd2 | v2]; try discriminate.
      * (* Gfun / Gfun *)
        cbn in Hgd.
        destruct (Ctypes.link_fundef fd1 fd2) as [fd|] eqn:Elf; [|discriminate].
        inversion Hgd; subst gd.
        apply Ctypes.link_fundef_either in Elf.
        destruct Elf as [Ef | Ef]; subst fd.
        { destruct fd1 as [f1 | ef1 ta1 tr1 cc1].
          - destruct H1 as [u [s [Hu Hs]]].
            exists u, s. split; [apply in_or_app; left; exact Hu | exact Hs].
          - destruct H1 as [u [s [Hu Hs]]].
            exists u, s. split; [apply in_or_app; left; exact Hu | exact Hs]. }
        { destruct fd2 as [f2 | ef2 ta2 tr2 cc2].
          - destruct H2 as [u [s [Hu Hs]]].
            exists u, s. split; [apply in_or_app; right; exact Hu | exact Hs].
          - destruct H2 as [u [s [Hu Hs]]].
            exists u, s. split; [apply in_or_app; right; exact Hu | exact Hs]. }
      * (* Gvar / Gvar *)
        cbn in Hgd.
        unfold Linking.link_vardef in Hgd; cbn in Hgd.
        destruct (Linking.link_varinit (AST.gvar_init v1) (AST.gvar_init v2)) as [init|] eqn:Elinit; [|discriminate].
        destruct (Bool.eqb (AST.gvar_readonly v1) (AST.gvar_readonly v2) &&
                  Bool.eqb (AST.gvar_volatile v1) (AST.gvar_volatile v2)) eqn:Eattr; [|discriminate].
        inversion Hgd; subst gd; simpl.
        destruct (AST.gvar_init v1) as [|i1 l1] eqn:Ei1;
        destruct (AST.gvar_init v2) as [|i2 l2] eqn:Ei2.
        { rewrite link_varinit_nil_l in Elinit. inversion Elinit; subst init.
          destruct H1 as [u [s [Hu Hs]]].
          exists u, s. split; [apply in_or_app; left; exact Hu | exact Hs]. }
        { rewrite link_varinit_nil_l in Elinit. inversion Elinit; subst init.
          apply andb_true_iff in Eattr; destruct Eattr as [Ero Evo].
          apply Bool.eqb_prop in Ero; apply Bool.eqb_prop in Evo.
          destruct H2 as [u [s [Hu [Hs [Hid [Hfn [Hro Hvo]]]]]]].
          exists u, s. repeat split; try (apply in_or_app; right; exact Hu);
            try assumption; congruence. }
        { rewrite link_varinit_nil_r in Elinit. inversion Elinit; subst init.
          destruct H1 as [u [s [Hu Hs]]].
          exists u, s. split; [apply in_or_app; left; exact Hu | exact Hs]. }
        { (* strong / strong -> impossible by Hdisj *)
          destruct H1 as [u1 [s1 [Hu1 [Hs1 [Hid1 _]]]]].
          destruct H2 as [u2 [s2 [Hu2 [Hs2 [Hid2 _]]]]].
          exfalso. eapply Hdisj; [exact Hu1 | exact Hu2 | exact Hs1 | exact Hs2 | congruence]. }
    + (* Only in p1 *)
      inversion Hgd; subst gd1.
      destruct (Hd1 sym gd Eg1) as [Hp1 H1].
      split; [rewrite Hpub12; apply in_or_app; left; exact Hp1|].
      destruct gd as [[f | ef ta tr cc] | v].
      * destruct H1 as [u [s [Hu Hs]]].
        exists u, s. split; [apply in_or_app; left; exact Hu | exact Hs].
      * destruct H1 as [u [s [Hu Hs]]].
        exists u, s. split; [apply in_or_app; left; exact Hu | exact Hs].
      * destruct (AST.gvar_init v);
          destruct H1 as [u [s [Hu Hs]]];
          exists u, s; (split; [apply in_or_app; left; exact Hu | exact Hs]).
    + (* Only in p2 *)
      inversion Hgd; subst gd2.
      destruct (Hd2 sym gd Eg2) as [Hp2 H2].
      split; [rewrite Hpub12; apply in_or_app; right; exact Hp2|].
      destruct gd as [[f | ef ta tr cc] | v].
      * destruct H2 as [u [s [Hu Hs]]].
        exists u, s. split; [apply in_or_app; right; exact Hu | exact Hs].
      * destruct H2 as [u [s [Hu Hs]]].
        exists u, s. split; [apply in_or_app; right; exact Hu | exact Hs].
      * destruct (AST.gvar_init v);
          destruct H2 as [u [s [Hu Hs]]];
          exists u, s; (split; [apply in_or_app; right; exact Hu | exact Hs]).
Qed.

(* Convert a non-empty list of aligned (tu_unit, Clight.program) pairs to CompCert nlist *)
Fixpoint nlist_to_list {A : Type} (l : nlist A) : list A :=
  match l with
  | nbase x => x :: nil
  | ncons x tl => x :: nlist_to_list tl
  end.

Fixpoint map_nlist {A B : Type} (f : A -> B) (l : nlist A) : nlist B :=
  match l with
  | nbase x => nbase (f x)
  | ncons x tl => ncons (f x) (map_nlist f tl)
  end.

Lemma nIn_map_nlist : forall {A B : Type} (f : A -> B) x l,
  nIn x l -> nIn (f x) (map_nlist f l).
Proof.
  intros A B f x l H. induction l; simpl in *.
  - subst. reflexivity.
  - destruct H as [Heq | Htl]; [subst; left; reflexivity | right; apply IHl; exact Htl].
Qed.

Inductive nlist_tu_align
  (ext_name : Z -> String.string)
  (ext_sig : btype -> AST.signature)
  : list tu_unit -> nlist Clight.program -> Prop :=
  | nta_base : forall u p,
      clight_prog_matches_tus ext_name ext_sig (u :: nil)
        (Ctypes.program_of_program p) (Ctypes.prog_types p) ->
      nlist_tu_align ext_name ext_sig (u :: nil) (nbase p)
  | nta_cons : forall u tus p ps,
      clight_prog_matches_tus ext_name ext_sig (u :: nil)
        (Ctypes.program_of_program p) (Ctypes.prog_types p) ->
      nlist_tu_align ext_name ext_sig tus ps ->
      nlist_tu_align ext_name ext_sig (u :: tus) (ncons p ps).

Lemma nlist_tu_align_nonempty : forall ext_name ext_sig tus ps,
  nlist_tu_align ext_name ext_sig tus ps -> tus <> nil.
Proof.
  intros ext_name ext_sig tus ps H.
  inversion H; discriminate.
Qed.

Lemma link_list_suffix_sound :
  forall ext_name ext_sig wl all_tus pref suf ps,
  validate_multi_tu wl all_tus = VOk tt ->
  all_tus = pref ++ suf ->
  nlist_tu_align ext_name ext_sig suf ps ->
  exists p_linked typs_linked,
    Linking.link_list (map_nlist (fun p => erase_gvar_info (Ctypes.program_of_program p)) ps) = Some p_linked /\
    Linking.link_list (map_nlist (@Ctypes.prog_types Clight.function) ps) = Some typs_linked /\
    clight_erased_prog_matches_tus ext_name ext_sig suf p_linked typs_linked.
Proof.
  intros ext_name ext_sig wl all_tus pref suf ps Hval Hsplit Halign.
  revert pref Hsplit.
  induction Halign as [u p Hp | u tus p ps Hp Hrest IH]; intros pref Hsplit.
  - exists (erase_gvar_info (Ctypes.program_of_program p)), (Ctypes.prog_types p).
    simpl. split; [reflexivity | split; [reflexivity | apply clight_prog_matches_erased; exact Hp]].
  - assert (Hsplit' : all_tus = (pref ++ u :: nil) ++ tus).
    { rewrite <- app_assoc. simpl. exact Hsplit. }
    destruct (IH (pref ++ u :: nil) Hsplit') as [p_rest [typs_rest [Hll_rest [Hty_rest Hm_rest]]]].
    assert (Hnd_all : check_no_dup_exports (flat_map tu_exports all_tus) = VOk tt).
    { destruct all_tus as [|u0 r]; [unfold validate_multi_tu in Hval; discriminate|].
      unfold validate_multi_tu, vbind in Hval.
      destruct (check_all_tus_valid (cp_machdep (tu_cil u0)) (kp_target (tu_clight u0))
                  (cp_main (tu_cil u0)) (u0 :: r)) as [[]|]; [|discriminate].
      destruct (check_all_composites_compat (u0 :: r)) as [[]|]; [|discriminate].
      destruct (check_no_dup_exports (flat_map tu_exports (u0 :: r))) as [[]|] eqn:Hnd;
        [reflexivity | discriminate]. }
    assert (Hdisj : forall u1 u2 s1 s2,
      In u1 (u :: nil) -> In u2 tus ->
      In s1 (tu_exports u1) -> In s2 (tu_exports u2) ->
      ss_id s1 = ss_id s2 -> False).
    { intros u1 u2 s1 s2 Hu1 Hu2 Hs1 Hs2 Hid.
      destruct Hu1 as [Heq | []]. subst u1.
      rewrite Hsplit in Hnd_all.
      rewrite flat_map_app in Hnd_all. simpl in Hnd_all.
      assert (Hnd_suf : check_no_dup_exports (tu_exports u ++ flat_map tu_exports tus) = VOk tt).
      { clear - Hnd_all.
        induction (flat_map tu_exports pref) as [|x xs IHx]; simpl in *; [exact Hnd_all|].
        destruct (Z.gtb (ss_id x) 0); [|discriminate].
        destruct (lookup_sym _ _); [discriminate|].
        apply IHx. exact Hnd_all. }
      eapply check_no_dup_exports_disjoint_app; [exact Hnd_suf | exact Hs1 | | exact Hid].
      apply in_flat_map. exists u2. split; assumption. }
    pose proof (link_two_tu_groups_sound ext_name ext_sig wl all_tus (u :: nil) tus
                  (erase_gvar_info (Ctypes.program_of_program p)) (Ctypes.prog_types p) p_rest typs_rest
                  Hval
                  (fun x Hx => ltac:(rewrite Hsplit; apply in_or_app; right; destruct Hx as [E|[]]; subst; left; reflexivity))
                  (fun x Hx => ltac:(rewrite Hsplit; apply in_or_app; right; right; exact Hx))
                  Hdisj
                  ltac:(discriminate)
                  (nlist_tu_align_nonempty _ _ _ _ Hrest)
                  (clight_prog_matches_erased _ _ _ _ _ Hp) Hm_rest) as [p12 [typs12 [Hlink12 [Hty12 Hm12]]]].
    exists p12, typs12. simpl. rewrite Hll_rest, Hty_rest.
    split; [exact Hlink12 | split; [exact Hty12 | exact Hm12]].
Qed.

Theorem validate_multi_tu_compcert_link_list_sound :
  forall ext_name ext_sig wl tus ps,
  validate_multi_tu wl tus = VOk tt ->
  nlist_tu_align ext_name ext_sig tus ps ->
  exists p_linked typs_linked,
    Linking.link_list (map_nlist (fun p => erase_gvar_info (Ctypes.program_of_program p)) ps) = Some p_linked /\
    Linking.link_list (map_nlist (@Ctypes.prog_types Clight.function) ps) = Some typs_linked /\
    (forall p, nIn p ps -> Linking.linkorder (erase_gvar_info (Ctypes.program_of_program p)) p_linked) /\
    (forall p, nIn p ps -> List.incl (Ctypes.prog_types p) typs_linked).
Proof.
  intros ext_name ext_sig wl tus ps Hval Halign.
  destruct (link_list_suffix_sound ext_name ext_sig wl tus nil tus ps Hval eq_refl Halign)
    as [p_linked [typs_linked [Hll [Hty _]]]].
  exists p_linked, typs_linked.
  split; [exact Hll | split; [exact Hty | split]].
  - intros p Hin.
    eapply Linking.link_list_linkorder;
      [exact Hll | apply (nIn_map_nlist (fun q => erase_gvar_info (Ctypes.program_of_program q))); exact Hin].
  - intros p Hin.
    eapply (@Linking.link_list_linkorder _ Ctypes.Linker_composite_defs);
      [exact Hty | apply nIn_map_nlist; exact Hin].
Qed.

Theorem validate_multi_tu_whole_program_ub_freedom :
  forall ext_name ext_sig wl tus ps,
  validate_multi_tu wl tus = VOk tt ->
  nlist_tu_align ext_name ext_sig tus ps ->
  (exists p_linked typs_linked,
     Linking.link_list (map_nlist (fun p => erase_gvar_info (Ctypes.program_of_program p)) ps) = Some p_linked /\
     Linking.link_list (map_nlist (@Ctypes.prog_types Clight.function) ps) = Some typs_linked) /\
  (forall u cf kf fe ge e le_cil le_cl m,
    In u tus ->
    In (cf, kf) (combine (cp_functions (tu_cil u)) (kp_functions (tu_clight u))) ->
    no_hoisted_set
      (CilClightNormalize.norm_cil_body (cf_return cf) (cf_body cf))
      (CilClightNormalize.norm_clight_body (kf_body kf)) ->
    temp_env_rel nil le_cil le_cl ->
    c99_stmt_ub_free fe ge e le_cil m (cf_body cf) ->
    exists tr le_cl' m' out,
      ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out).
Proof.
  intros ext_name ext_sig wl tus ps Hval Halign.
  split.
  - destruct (validate_multi_tu_compcert_link_list_sound ext_name ext_sig wl tus ps Hval Halign)
      as [p_linked [typs_linked [Hll [Hty _]]]].
    exists p_linked, typs_linked. split; assumption.
  - intros u cf kf fe ge e le_cil le_cl m Hu Hin Hnh Hrel Hub.
    pose proof (validate_multi_tu_checks_each_tu wl tus u Hval Hu) as Hvp.
    eapply full_stack_ub_freedom_handoff; eassumption.
Qed.

(* ========================================================================= *)
(* 5. Checked Multi-TU Validator with Verified ID Bijection & Extern Table   *)
(* ========================================================================= *)

Definition validate_multi_tu_checked
  (global_syms global_comps : list id_binding)
  (tu_sym_tbls tu_comp_tbls : list (list id_binding))
  (extern_specs : list extern_spec_entry)
  (tus : list tu_unit)
  : validation_result unit :=
  vbind (check_id_bijection CrossTuInterfaceMismatch global_syms) (fun _ =>
  vbind (check_id_bijection CrossTuCompositeMismatch global_comps) (fun _ =>
  vbind (check_tu_id_tables CrossTuInterfaceMismatch global_syms tu_sym_tbls tus) (fun _ =>
  vbind (check_tu_id_tables CrossTuCompositeMismatch global_comps tu_comp_tbls tus) (fun _ =>
  vbind (check_tu_ids_covered global_syms global_comps tus) (fun _ =>
  vbind (validate_extern_spec_table global_syms extern_specs) (fun wl =>
    validate_multi_tu wl tus)))))).

Theorem validate_multi_tu_checked_sound :
  forall ext_name ext_sig global_syms global_comps tu_sym_tbls tu_comp_tbls
         extern_specs tus ps,
  validate_multi_tu_checked global_syms global_comps tu_sym_tbls tu_comp_tbls
    extern_specs tus = VOk tt ->
  nlist_tu_align ext_name ext_sig tus ps ->
  (forall e1 e2, In e1 global_syms -> In e2 global_syms ->
     ib_name e1 = ib_name e2 <-> ib_id e1 = ib_id e2) /\
  (forall e1 e2, In e1 global_comps -> In e2 global_comps ->
     ib_name e1 = ib_name e2 <-> ib_id e1 = ib_id e2) /\
  (forall tbl1 tbl2 b1 b2,
     In tbl1 tu_sym_tbls -> In tbl2 tu_sym_tbls ->
     In b1 tbl1 -> In b2 tbl2 ->
     In b1 global_syms /\ In b2 global_syms /\
     (ib_name b1 = ib_name b2 <-> ib_id b1 = ib_id b2)) /\
  (forall tbl1 tbl2 b1 b2,
     In tbl1 tu_comp_tbls -> In tbl2 tu_comp_tbls ->
     In b1 tbl1 -> In b2 tbl2 ->
     In b1 global_comps /\ In b2 global_comps /\
     (ib_name b1 = ib_name b2 <-> ib_id b1 = ib_id b2)) /\
  (forall u imp,
     In u tus -> In imp (tu_imports u) ->
     (exists u_def exp, In u_def tus /\ In exp (tu_exports u_def) /\
                        sym_sig_import_matches_export imp exp = true) \/
     (exists e, In e extern_specs /\ es_sig e = imp /\ es_audited e = true /\
                In (mk_id_binding (es_name e) (ss_id imp)) global_syms)) /\
  (exists p_linked typs_linked,
     Linking.link_list (map_nlist (fun p => erase_gvar_info (Ctypes.program_of_program p)) ps) = Some p_linked /\
     Linking.link_list (map_nlist (@Ctypes.prog_types Clight.function) ps) = Some typs_linked /\
     (forall p, nIn p ps -> Linking.linkorder (erase_gvar_info (Ctypes.program_of_program p)) p_linked) /\
     (forall p, nIn p ps -> List.incl (Ctypes.prog_types p) typs_linked)) /\
  (forall u cf kf fe ge e le_cil le_cl m,
     In u tus ->
     In (cf, kf) (combine (cp_functions (tu_cil u)) (kp_functions (tu_clight u))) ->
     no_hoisted_set
       (CilClightNormalize.norm_cil_body (cf_return cf) (cf_body cf))
       (CilClightNormalize.norm_clight_body (kf_body kf)) ->
     temp_env_rel nil le_cil le_cl ->
     c99_stmt_ub_free fe ge e le_cil m (cf_body cf) ->
     exists tr le_cl' m' out,
       ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out).
Proof.
  intros ext_name ext_sig global_syms global_comps tu_sym_tbls tu_comp_tbls
         extern_specs tus ps Hchk Halign.
  unfold validate_multi_tu_checked, vbind in Hchk.
  destruct (check_id_bijection CrossTuInterfaceMismatch global_syms) as [[]|] eqn:Hbs;
    [|discriminate].
  destruct (check_id_bijection CrossTuCompositeMismatch global_comps) as [[]|] eqn:Hbc;
    [|discriminate].
  destruct (check_tu_id_tables CrossTuInterfaceMismatch global_syms tu_sym_tbls tus) as [[]|] eqn:Hts;
    [|discriminate].
  destruct (check_tu_id_tables CrossTuCompositeMismatch global_comps tu_comp_tbls tus) as [[]|] eqn:Htc;
    [|discriminate].
  destruct (check_tu_ids_covered global_syms global_comps tus) as [[]|] eqn:Hcov;
    [|discriminate].
  destruct (validate_extern_spec_table global_syms extern_specs) as [wl|] eqn:Hext;
    [|discriminate].
  pose proof (validate_extern_spec_table_sound global_syms extern_specs wl Hext)
    as [Hwl [Hext_ok _]].
  pose proof (validate_multi_tu_compcert_link_list_sound ext_name ext_sig wl tus ps Hchk Halign)
    as Hlink.
  pose proof (validate_multi_tu_whole_program_ub_freedom ext_name ext_sig wl tus ps Hchk Halign)
    as [_ Hub].
  split.
  - intros e1 e2 H1 H2; split; intro Heq.
    + eapply check_id_bijection_functional; [exact Hbs | exact H1 | exact H2 | exact Heq].
    + eapply check_id_bijection_injective; [exact Hbs | exact H1 | exact H2 | exact Heq].
  - split.
    + intros e1 e2 H1 H2; split; intro Heq.
      * eapply check_id_bijection_functional; [exact Hbc | exact H1 | exact H2 | exact Heq].
      * eapply check_id_bijection_injective; [exact Hbc | exact H1 | exact H2 | exact Heq].
    + split.
      * intros tbl1 tbl2 b1 b2 Ht1 Ht2 Hb1 Hb2.
        destruct (check_tu_id_tables_in _ _ _ _ tbl1 Hts Ht1) as [_ Ha1].
        destruct (check_tu_id_tables_in _ _ _ _ tbl2 Hts Ht2) as [_ Ha2].
        destruct (check_tu_id_agreement_sound _ _ _ _ Hbs Ha1 Ha2) as [Hg1 [Hg2 Hbij]].
        split; [apply Hg1; exact Hb1 | split; [apply Hg2; exact Hb2 | apply Hbij; assumption]].
      * split.
        -- intros tbl1 tbl2 b1 b2 Ht1 Ht2 Hb1 Hb2.
           destruct (check_tu_id_tables_in _ _ _ _ tbl1 Htc Ht1) as [_ Ha1].
           destruct (check_tu_id_tables_in _ _ _ _ tbl2 Htc Ht2) as [_ Ha2].
           destruct (check_tu_id_agreement_sound _ _ _ _ Hbc Ha1 Ha2) as [Hg1 [Hg2 Hbij]].
           split; [apply Hg1; exact Hb1 | split; [apply Hg2; exact Hb2 | apply Hbij; assumption]].
        -- split.
           ++ intros u imp Hu Himp.
              destruct (validate_multi_tu_resolves_imports wl tus u imp Hchk Hu Himp)
                as [Hdef | Hin_wl].
              ** left. exact Hdef.
              ** right. rewrite Hwl in Hin_wl.
                 apply in_map_iff in Hin_wl.
                 destruct Hin_wl as [e [Hsig He_in]].
                 destruct (Hext_ok e He_in) as [Haud [_ [_ [_ [_ [_ [_ Hbind]]]]]]].
                 exists e. subst imp. repeat split; assumption.
           ++ split; [exact Hlink | exact Hub].
Qed.

Theorem sym_sig_import_matches_extern_incomplete_array :
  forall id elem1 elem2 len vol ro gvol,
  btype_complete_object elem1 = true ->
  len > 0 ->
  let imp := mk_sym_sig id false (BTarray elem1 0 vol) ro gvol in
  let exp := mk_sym_sig id false (BTarray elem2 len vol) ro gvol in
  sym_sig_import_matches_export imp exp = btype_eqb elem1 elem2.
Proof.
  intros id elem1 elem2 len vol ro gvol Hcomp Hlen imp exp.
  unfold sym_sig_import_matches_export.
  destruct (sym_sig_eqb imp exp) eqn:Eeq.
  - apply sym_sig_eqb_eq in Eeq. unfold imp, exp in Eeq. inversion Eeq. lia.
  - unfold imp, exp; simpl.
    rewrite !Z.eqb_refl, !Bool.eqb_reflx, Hcomp.
    assert (Hgt : Z.gtb len 0 = true) by (apply Z.gtb_lt; lia).
    rewrite Hgt. destruct (btype_eqb elem1 elem2); reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Tier D Multi-TU Checked Validator with Audited Variadic Externs        *)
(* ========================================================================= *)

Definition vararg_spec_to_sym_sig (e : vararg_extern_spec_entry) : sym_sig :=
  let s := ves_sig e in
  mk_sym_sig (bfs_id s) true (BTfunction (bfs_args s) (bfs_res s)) false false.

Definition validate_multi_tu_checked_vararg
  (ptr64 char_signed : bool) (file_cid : Z)
  (global_syms global_comps : list id_binding)
  (tu_sym_tbls tu_comp_tbls : list (list id_binding))
  (extern_specs : list extern_spec_entry)
  (vararg_specs : list vararg_extern_spec_entry)
  (tus : list tu_unit)
  : validation_result (list bfunsig) :=
  vbind (check_id_bijection CrossTuInterfaceMismatch global_syms) (fun _ =>
  vbind (check_id_bijection CrossTuCompositeMismatch global_comps) (fun _ =>
  vbind (check_tu_id_tables CrossTuInterfaceMismatch global_syms tu_sym_tbls tus) (fun _ =>
  vbind (check_tu_id_tables CrossTuCompositeMismatch global_comps tu_comp_tbls tus) (fun _ =>
  vbind (check_tu_ids_covered global_syms global_comps tus) (fun _ =>
  vbind (validate_extern_spec_table global_syms extern_specs) (fun wl =>
  vbind (validate_vararg_extern_table_audited ptr64 char_signed file_cid
           global_syms vararg_specs) (fun va_sigs =>
  vbind (validate_multi_tu (wl ++ map vararg_spec_to_sym_sig vararg_specs) tus)
    (fun _ => VOk va_sigs)))))))).
