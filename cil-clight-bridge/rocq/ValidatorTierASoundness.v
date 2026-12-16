(** * ValidatorTierASoundness: CompCert 3.18 soundness and fail-closed
      rejection theorems for Tier A C99 extensions in CilClightValidator:
      1. Read-only string literals (hoisted char arrays with NUL terminator)
      2. Global pointer-offset initializers (IDAddrof sym ofs)
      3. Incomplete extern array declarations (Tarray elem 0, gvar_init = nil)
      4. Static union global initializers (exact byte size + padding match)

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors,
    zero Admitted, and zero custom axioms. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Globalenvs Memory Linking.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightValidator.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Auxiliary lemmas linking CilBridgeTypes/Validator to CompCert 3.18     *)
(* ========================================================================= *)

Lemma btype_comp_kinds_ok_closed : forall ce t,
  btype_comp_kinds_ok ce t = true ->
  btype_composites_closed ce t.
Proof.
  induction t; simpl; intro H; try exact I.
  - apply IHt; exact H.
  - destruct (lookup_comp ce cid) as [c|] eqn:E; [exists c; reflexivity | discriminate].
  - destruct (lookup_comp ce cid) as [c|] eqn:E; [exists c; reflexivity | discriminate].
Qed.

Lemma init_list_size_map_int8 : forall ptr64 bs,
  init_list_size ptr64 (map IDInt8 bs) = Z.of_nat (length bs).
Proof.
  intros ptr64. induction bs as [|b tl IH]; [reflexivity|].
  change (length (b :: tl)) with (S (length tl)).
  rewrite Nat2Z.inj_succ.
  cbn [map init_list_size init_datum_size].
  rewrite IH. lia.
Qed.

Lemma byte_in_char_range_init_wf : forall ptr64 sg b,
  byte_in_char_range sg b = true ->
  init_datum_wf ptr64 (IDInt8 b) = true.
Proof.
  intros ptr64 sg b H.
  destruct sg; simpl in *;
    apply andb_true_iff in H; destruct H as [Hlo Hhi];
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi;
    apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma byte_in_char_range_repr : forall sg b,
  byte_in_char_range sg b = true ->
  match sg with
  | BSigned => Int.signed (Int.repr b) = b
  | BUnsigned => Int.unsigned (Int.repr b) = b
  end.
Proof.
  intros sg b H.
  destruct sg; simpl in H;
    apply andb_true_iff in H; destruct H as [Hlo Hhi];
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
  - apply Int.signed_repr.
    change Int.min_signed with (-2147483648).
    change Int.max_signed with 2147483647.
    lia.
  - apply Int.unsigned_repr.
    change Int.max_unsigned with 4294967295.
    lia.
Qed.

Lemma validate_init_list_refl_of_wf : forall ptr64 l,
  init_list_wf ptr64 l = true ->
  validate_init_list ptr64 l l = VOk tt.
Proof.
  intros ptr64.
  induction l as [|d tl IH]; simpl; intro H; [reflexivity|].
  unfold init_list_wf in H. simpl in H.
  apply andb_true_iff in H. destruct H as [Hd Htl].
  assert (Hchk : check_init_datum_wf ptr64 d = VOk tt).
  { destruct d as [v | v | v | v | b | b | n | sym ofs];
      unfold check_init_datum_wf; simpl in *;
      try (rewrite Hd; reflexivity).
    apply andb_true_iff in Hd; destruct Hd as [H1 Ho2].
    apply andb_true_iff in H1; destruct H1 as [Hs Ho1].
    rewrite Hs, Ho1, Ho2. reflexivity. }
  unfold validate_init_datum, vbind.
  rewrite Hchk.
  assert (Hrefl : init_datum_eqb d d = true) by (apply init_datum_eqb_eq; reflexivity).
  rewrite Hrefl.
  apply IH. exact Htl.
Qed.

Lemma map_nth_error_some : forall (A B : Type) (f : A -> B) (l : list A) (n : nat) (x : A),
  nth_error l n = Some x ->
  nth_error (map f l) n = Some (f x).
Proof.
  intros A B f l.
  induction l as [|hd tl IH]; intros [|n'] x H; simpl in *; try discriminate.
  - inversion H; subst. reflexivity.
  - apply IH; exact H.
Qed.

(* ========================================================================= *)
(* 2. Read-only string literals: CompCert 3.18 soundness & rejection         *)
(* ========================================================================= *)

Theorem validate_strlit_global_sound : forall g1 g2 cce,
  validate_strlit_global g1 g2 = VOk tt ->
  g1 = g2 /\
  to_globvar g1 = to_globvar g2 /\
  Genv.perm_globvar (to_globvar g1) = Readable /\
  exists sg len bytes,
    gv_type g1 = BTarray (BTint BI8 sg false) len false /\
    gv_readonly g1 = true /\
    gv_volatile g1 = false /\
    gv_init g1 = map IDInt8 bytes /\
    len = Z.of_nat (length bytes) /\
    len >= 1 /\
    last_byte_is_zero bytes = true /\
    AST.init_data_list_size (AST.gvar_init (to_globvar g1)) =
      Ctypes.sizeof cce (AST.gvar_info (to_globvar g1)) /\
    nth_error (AST.gvar_init (to_globvar g1)) (length bytes - 1) =
      Some (AST.Init_int8 Int.zero) /\
    Forall (fun b =>
      match sg with
      | BSigned => Int.signed (Int.repr b) = b
      | BUnsigned => Int.unsigned (Int.repr b) = b
      end) bytes.
Proof.
  intros g1 g2 cce H.
  pose proof (validate_strlit_global_eq g1 g2 H) as Heq.
  subst g2.
  destruct g1 as [id t ro vol ini].
  unfold validate_strlit_global in H; simpl in H.
  destruct (Z.gtb id 0 && Z.eqb id id) eqn:Eid; [|discriminate].
  destruct vol; [discriminate|].
  destruct ro; [|discriminate].
  destruct (validate_type t t) as [[]|] eqn:Et; [|discriminate].
  destruct t as [| | | | | elem len vol_arr | | |]; try discriminate.
  destruct elem as [| sz sg vol_ch | | | | | | |]; try discriminate.
  destruct sz; try discriminate.
  destruct vol_ch; [discriminate|].
  destruct vol_arr; [discriminate|].
  destruct (Z.geb len 1) eqn:Hlen1; [|discriminate].
  destruct (strlit_bytes_of_init ini) as [bs|] eqn:Hbs; [|discriminate].
  destruct (Z.eqb (Z.of_nat (length bs)) len) eqn:Hlen_eq; [|discriminate].
  destruct (forallb (byte_in_char_range sg) bs) eqn:Hrange; [|discriminate].
  destruct (last_byte_is_zero bs) eqn:Hnul; [|discriminate].
  apply Z.geb_le in Hlen1.
  apply Z.eqb_eq in Hlen_eq.
  apply strlit_bytes_of_init_inv in Hbs.
  subst ini.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  exists sg, len, bs.
  repeat split; try reflexivity; try lia; try exact Hnul.
  - unfold to_globvar; cbn [AST.gvar_init AST.gvar_info gv_init gv_type].
    rewrite <- to_init_data_list_size_agree.
    rewrite init_list_size_map_int8.
    change (Ctypes.sizeof cce (to_ctype (BTarray (BTint BI8 sg false) len false)))
      with (1 * Z.max 0 len).
    lia.
  - unfold to_globvar, to_init_data_list; simpl.
    pose proof (last_byte_is_zero_spec bs Hnul) as [_ Hlast].
    rewrite map_map.
    change Int.zero with (Int.repr 0).
    eapply (map_nth_error_some Z AST.init_data (fun x => AST.Init_int8 (Int.repr x))).
    exact Hlast.
  - apply Forall_forall. intros b Hin.
    rewrite forallb_forall in Hrange.
    apply byte_in_char_range_repr.
    apply Hrange; exact Hin.
Qed.

Theorem validate_strlit_sound : forall s1 s2 cce,
  validate_strlit s1 s2 = VOk tt ->
  s1 = s2 /\
  sl_is_wide s1 = false /\
  sl_readonly s1 = true /\
  sl_volatile s1 = false /\
  to_strlit_globvar s1 = to_strlit_globvar s2 /\
  Genv.perm_globvar (to_strlit_globvar s1) = Readable /\
  AST.init_data_list_size (AST.gvar_init (to_strlit_globvar s1)) =
    Ctypes.sizeof cce (AST.gvar_info (to_strlit_globvar s1)) /\
  nth_error (AST.gvar_init (to_strlit_globvar s1)) (length (sl_bytes s1) - 1) =
    Some (AST.Init_int8 Int.zero).
Proof.
  intros s1 s2 cce H.
  pose proof (validate_strlit_eq s1 s2 H) as Heq.
  subst s2.
  unfold validate_strlit in H.
  destruct (sl_is_wide s1) eqn:Hw; [discriminate|].
  simpl in H.
  pose proof (validate_strlit_global_sound (strlit_to_global s1) (strlit_to_global s1) cce H)
    as [_ [_ [Hperm [sg [len [bytes [_ [Hro [Hvol [Hini [_ [_ [_ [Hsz [Hnul _]]]]]]]]]]]]]]].
  unfold to_strlit_globvar.
  unfold strlit_to_global, strlit_init in Hini; simpl in Hini.
  assert (Hbs : bytes = sl_bytes s1).
  { pose proof (f_equal strlit_bytes_of_init Hini) as Hm.
    rewrite !strlit_bytes_of_init_map in Hm.
    inversion Hm; reflexivity. }
  subst bytes.
  repeat split; try reflexivity; assumption.
Qed.

Theorem validate_strlit_expr_eval_sound : forall (ge : Clight.genv) e le m s1 s2 blk,
  validate_strlit s1 s2 = VOk tt ->
  Maps.PTree.get (pos_of_z (sl_id s1)) e = None ->
  Genv.find_symbol ge (pos_of_z (sl_id s1)) = Some blk ->
  Clight.eval_expr ge e le m (cil_to_clight_expr (CEVar (sl_id s1) (strlit_btype s1)))
    (Values.Vptr blk Ptrofs.zero) /\
  Clight.eval_expr ge e le m (to_clight_expr (KEVar (sl_id s2) (strlit_btype s2)))
    (Values.Vptr blk Ptrofs.zero).
Proof.
  intros ge e le m s1 s2 blk Hval Hloc Hsym.
  pose proof (validate_strlit_eq s1 s2 Hval) as Heq. subst s2.
  unfold validate_strlit in Hval.
  destruct (sl_is_wide s1); [discriminate|].
  simpl in Hval.
  pose proof (validate_strlit_global_sound (strlit_to_global s1) (strlit_to_global s1)
                (Maps.PTree.empty _) Hval) as [_ [_ [_ [sg [len [bytes [Hty _]]]]]]].
  simpl in Hty.
  split; eapply Clight.eval_Elvalue.
  - eapply Clight.eval_Evar_global; [exact Hloc | exact Hsym].
  - cbn [cil_to_clight_expr Clight.typeof]. rewrite Hty. simpl. apply Clight.deref_loc_reference. reflexivity.
  - eapply Clight.eval_Evar_global; [exact Hloc | exact Hsym].
  - cbn [to_clight_expr Clight.typeof]. rewrite Hty. simpl. apply Clight.deref_loc_reference. reflexivity.
Qed.

Theorem validate_strlit_implies_global_checked : forall ptr64 md ce g1 g2,
  validate_strlit_global g1 g2 = VOk tt ->
  validate_global_checked ptr64 md ce g1 g2 = VOk tt.
Proof.
  intros ptr64 md ce g1 g2 H.
  pose proof (validate_strlit_global_eq g1 g2 H) as Heq. subst g2.
  destruct g1 as [id t ro vol ini].
  unfold validate_strlit_global in H; simpl in H.
  destruct (Z.gtb id 0 && Z.eqb id id) eqn:Eid; [|discriminate].
  destruct vol; [discriminate|].
  destruct ro; [|discriminate].
  destruct (validate_type t t) as [[]|] eqn:Et; [|discriminate].
  destruct t as [| | | | | elem len vol_arr | | |]; try discriminate.
  destruct elem as [| sz sg vol_ch | | | | | | |]; try discriminate.
  destruct sz; try discriminate.
  destruct vol_ch; [discriminate|].
  destruct vol_arr; [discriminate|].
  destruct (Z.geb len 1) eqn:Hlen1; [|discriminate].
  destruct (strlit_bytes_of_init ini) as [bs|] eqn:Hbs; [|discriminate].
  destruct (Z.eqb (Z.of_nat (length bs)) len) eqn:Hlen_eq; [|discriminate].
  destruct (forallb (byte_in_char_range sg) bs) eqn:Hrange; [|discriminate].
  destruct (last_byte_is_zero bs) eqn:Hnul; [|discriminate].
  apply Z.geb_le in Hlen1. apply Z.eqb_eq in Hlen_eq.
  apply strlit_bytes_of_init_inv in Hbs. subst ini.
  destruct bs as [|b0 tl]; [simpl in Hnul; discriminate|].
  unfold validate_global_checked; cbn [gv_id gv_volatile gv_readonly gv_type gv_init].
  rewrite Eid, !Bool.eqb_reflx, validate_type_refl.
  cbn [negb vbind btype_complete_object btype_comp_kinds_ok].
  assert (Hgt0 : Z.gtb len 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt0. cbn [andb negb].
  assert (Hwf : init_list_wf ptr64 (map IDInt8 (b0 :: tl)) = true).
  { unfold init_list_wf. apply forallb_forall. intros d Hin.
    apply in_map_iff in Hin. destruct Hin as [b [Hd Hbin]]. subst d.
    rewrite forallb_forall in Hrange.
    eapply byte_in_char_range_init_wf. apply Hrange; exact Hbin. }
  pose proof (validate_init_list_refl_of_wf ptr64 (map IDInt8 (b0 :: tl)) Hwf) as Hvil.
  cbn [map] in Hvil |- *.
  rewrite Hvil. cbn [vbind].
  change (cil_sizeof_type md ce (BTarray (BTint BI8 sg false) len false)) with (1 * Z.max 0 len).
  assert (Hsz : 1 * Z.max 0 len = len) by lia.
  rewrite Hsz, Hgt0. cbn [negb].
  change (IDInt8 b0 :: map IDInt8 tl) with (map IDInt8 (b0 :: tl)).
  rewrite init_list_size_map_int8, Hlen_eq, Z.eqb_refl.
  reflexivity.
Qed.

Theorem validate_strlit_rejects_non_readonly : forall s1 s2,
  sl_is_wide s1 = false ->
  sl_is_wide s2 = false ->
  sl_id s1 > 0 ->
  sl_id s1 = sl_id s2 ->
  sl_volatile s1 = false ->
  sl_volatile s2 = false ->
  sl_readonly s1 = false ->
  validate_strlit s1 s2 = VErr (GlobalInitMismatch 20).
Proof.
  intros s1 s2 Hw1 Hw2 Hpos Hid Hv1 Hv2 Hro.
  unfold validate_strlit, validate_strlit_global, strlit_to_global; simpl.
  rewrite Hw1, Hw2, Hv1, Hv2, Hro.
  assert (Hgt : Z.gtb (sl_id s1) 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt, Hid, Z.eqb_refl. reflexivity.
Qed.

Theorem validate_strlit_rejects_wide : forall s1 s2,
  sl_is_wide s1 = true ->
  validate_strlit s1 s2 = VErr (TypeOrSignednessMismatch 21).
Proof.
  intros s1 s2 Hw. unfold validate_strlit. rewrite Hw. reflexivity.
Qed.

Theorem validate_strlit_rejects_missing_nul : forall id (cs : bool) (bs : list Z),
  id > 0 ->
  (length bs >= 1)%nat ->
  forallb (byte_in_char_range (if cs then BSigned else BUnsigned)) bs = true ->
  last_byte_is_zero bs = false ->
  let s := mk_strlit_desc id cs bs true false false in
  validate_strlit s s = VErr (GlobalInitMismatch 22).
Proof.
  intros id cs bs Hpos Hlen Hrange Hnonul s.
  unfold s, validate_strlit, validate_strlit_global, strlit_to_global, strlit_btype, strlit_init; simpl.
  assert (Hgt : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt, Z.eqb_refl. simpl.
  rewrite validate_type_refl. simpl.
  assert (Hge1 : Z.geb (Z.of_nat (length bs)) 1 = true) by (apply Z.geb_le; lia).
  rewrite Hge1, strlit_bytes_of_init_map, Z.eqb_refl, Hrange, Hnonul.
  reflexivity.
Qed.

Theorem validate_strlit_rejects_payload_mismatch : forall id (cs : bool) (bs1 bs2 : list Z),
  id > 0 ->
  length bs1 = length bs2 ->
  (length bs1 >= 1)%nat ->
  forallb (byte_in_char_range (if cs then BSigned else BUnsigned)) bs1 = true ->
  last_byte_is_zero bs1 = true ->
  bs1 <> bs2 ->
  let s1 := mk_strlit_desc id cs bs1 true false false in
  let s2 := mk_strlit_desc id cs bs2 true false false in
  validate_strlit s1 s2 = VErr (GlobalInitMismatch 23).
Proof.
  intros id cs bs1 bs2 Hpos Hlen Hge1 Hrange Hnul Hneq s1 s2.
  unfold s1, s2, validate_strlit, validate_strlit_global, strlit_to_global, strlit_btype, strlit_init; simpl.
  assert (Hgt : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt, Z.eqb_refl, Hlen. simpl.
  rewrite validate_type_refl. simpl.
  assert (Hlen1 : Z.geb (Z.of_nat (length bs2)) 1 = true) by (apply Z.geb_le; lia).
  rewrite Hlen1, strlit_bytes_of_init_map, Hlen, Z.eqb_refl, Hrange, Hnul. simpl.
  destruct (init_list_eqb (map IDInt8 bs1) (map IDInt8 bs2)) eqn:E; [|reflexivity].
  apply init_list_eqb_eq in E.
  pose proof (f_equal strlit_bytes_of_init E) as Hm.
  rewrite !strlit_bytes_of_init_map in Hm.
  inversion Hm. contradiction.
Qed.

Theorem validate_strlit_global_rejects_length_mismatch : forall id sg len (bs : list Z),
  id > 0 ->
  len >= 1 ->
  Z.of_nat (length bs) <> len ->
  let g := mk_global_var_desc id (BTarray (BTint BI8 sg false) len false) true false (map IDInt8 bs) in
  validate_strlit_global g g = VErr (GlobalInitMismatch 21).
Proof.
  intros id sg len bs Hpos Hlen Hneq g.
  unfold g, validate_strlit_global; simpl.
  assert (Hgt : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  assert (Hge : Z.geb len 1 = true) by (apply Z.geb_le; lia).
  rewrite Hgt, Z.eqb_refl. simpl.
  rewrite validate_type_refl. simpl.
  rewrite Hge, strlit_bytes_of_init_map.
  destruct (Z.eqb (Z.of_nat (length bs)) len) eqn:E; [|reflexivity].
  apply Z.eqb_eq in E. contradiction.
Qed.

(* ========================================================================= *)
(* 3. Global pointer-offset initializers (IDAddrof): CompCert soundness      *)
(* ========================================================================= *)

Theorem validate_init_datum_addrof_sound : forall s1 o1 s2 o2,
  validate_init_datum Archi.ptr64 (IDAddrof s1 o1) (IDAddrof s2 o2) = VOk tt ->
  s1 = s2 /\
  o1 = o2 /\
  s1 > 0 /\
  0 <= o1 <= Ptrofs.max_unsigned /\
  to_init_data (IDAddrof s1 o1) = AST.Init_addrof (pos_of_z s1) (Ptrofs.repr o1) /\
  Ptrofs.unsigned (Ptrofs.repr o1) = o1 /\
  (forall (ge : Genv.t Clight.fundef Ctypes.type) m b p,
     Genv.store_init_data ge m b p (to_init_data (IDAddrof s1 o1)) =
     Genv.store_init_data ge m b p (to_init_data (IDAddrof s2 o2))) /\
  (forall (ge : Genv.t Clight.fundef Ctypes.type) m b p b',
     Genv.find_symbol ge (pos_of_z s1) = Some b' ->
     Genv.store_init_data ge m b p (to_init_data (IDAddrof s1 o1)) =
     Mem.store AST.Mptr m b p (Values.Vptr b' (Ptrofs.repr o1))).
Proof.
  intros s1 o1 s2 o2 H.
  apply validate_init_datum_eq in H. destruct H as [Heq Hwf].
  inversion Heq; subst s2 o2.
  simpl in Hwf.
  apply andb_true_iff in Hwf; destruct Hwf as [H1 Ho2].
  apply andb_true_iff in H1; destruct H1 as [Hs Ho1].
  apply Z.gtb_lt in Hs.
  apply Z.leb_le in Ho1.
  apply Z.leb_le in Ho2.
  rewrite ptr_max_unsigned_compcert in Ho2.
  repeat split; try reflexivity; try lia.
  - apply Ptrofs.unsigned_repr. lia.
  - intros ge m b p b' Hfind.
    unfold to_init_data, Genv.store_init_data.
    rewrite Hfind. reflexivity.
Qed.

Theorem validate_init_datum_rejects_neg_offset : forall ptr64 s1 o1 s2 o2,
  s1 > 0 ->
  o1 < 0 ->
  validate_init_datum ptr64 (IDAddrof s1 o1) (IDAddrof s2 o2) =
    VErr (GlobalInitMismatch 12).
Proof.
  intros ptr64 s1 o1 s2 o2 Hs Ho.
  unfold validate_init_datum, check_init_datum_wf, vbind.
  assert (Hgt : Z.gtb s1 0 = true) by (apply Z.gtb_lt; lia).
  assert (Hle : Z.leb 0 o1 = false) by (apply Z.leb_gt; lia).
  rewrite Hgt, Hle. reflexivity.
Qed.

Theorem validate_init_datum_rejects_oob_offset : forall ptr64 s1 o1 s2 o2,
  s1 > 0 ->
  o1 > ptr_max_unsigned ptr64 ->
  validate_init_datum ptr64 (IDAddrof s1 o1) (IDAddrof s2 o2) =
    VErr (GlobalInitMismatch 13).
Proof.
  intros ptr64 s1 o1 s2 o2 Hs Ho.
  unfold validate_init_datum, check_init_datum_wf, vbind.
  assert (Hgt : Z.gtb s1 0 = true) by (apply Z.gtb_lt; lia).
  assert (Hle0 : Z.leb 0 o1 = true).
  { apply Z.leb_le. unfold ptr_max_unsigned in Ho. destruct ptr64; lia. }
  assert (Hhi : Z.leb o1 (ptr_max_unsigned ptr64) = false) by (apply Z.leb_gt; lia).
  rewrite Hgt, Hle0, Hhi. reflexivity.
Qed.

Theorem validate_init_datum_rejects_offset_mismatch : forall ptr64 s o1 o2,
  s > 0 ->
  0 <= o1 <= ptr_max_unsigned ptr64 ->
  0 <= o2 <= ptr_max_unsigned ptr64 ->
  o1 <> o2 ->
  validate_init_datum ptr64 (IDAddrof s o1) (IDAddrof s o2) =
    VErr (GlobalInitMismatch 3).
Proof.
  intros ptr64 s o1 o2 Hs [Ho1a Ho1b] [Ho2a Ho2b] Hneq.
  unfold validate_init_datum, check_init_datum_wf, vbind.
  assert (Hgt : Z.gtb s 0 = true) by (apply Z.gtb_lt; lia).
  assert (H1a : Z.leb 0 o1 = true) by (apply Z.leb_le; lia).
  assert (H1b : Z.leb o1 (ptr_max_unsigned ptr64) = true) by (apply Z.leb_le; lia).
  assert (H2a : Z.leb 0 o2 = true) by (apply Z.leb_le; lia).
  assert (H2b : Z.leb o2 (ptr_max_unsigned ptr64) = true) by (apply Z.leb_le; lia).
  rewrite Hgt, H1a, H1b, H2a, H2b. simpl.
  rewrite Z.eqb_refl. simpl.
  destruct (Z.eqb o1 o2) eqn:E; [apply Z.eqb_eq in E; contradiction | reflexivity].
Qed.

(* ========================================================================= *)
(* 4. Incomplete extern array declarations: CompCert soundness & rejection   *)
(* ========================================================================= *)

Theorem validate_extern_array_decl_sound : forall g1 g2,
  validate_extern_array_decl g1 g2 = VOk tt ->
  g1 = g2 /\
  to_globvar g1 = to_globvar g2 /\
  AST.gvar_init (to_globvar g1) = nil /\
  AST.init_data_list_size (AST.gvar_init (to_globvar g1)) = 0 /\
  (exists elem vol,
     gv_type g1 = BTarray elem 0 vol /\
     btype_complete_object elem = true /\
     AST.gvar_info (to_globvar g1) = Ctypes.Tarray (to_ctype elem) 0 (to_attr vol)) /\
  (forall cce, Ctypes.sizeof cce (AST.gvar_info (to_globvar g1)) = 0) /\
  (forall init_def, Linking.link_varinit (AST.gvar_init (to_globvar g1)) init_def = Some init_def).
Proof.
  intros g1 g2 H.
  pose proof (validate_extern_array_decl_eq g1 g2 H) as Heq. subst g2.
  destruct g1 as [id t ro vol ini].
  unfold validate_extern_array_decl in H; simpl in H.
  destruct (Z.gtb id 0 && Z.eqb id id); [|discriminate].
  rewrite !Bool.eqb_reflx in H. simpl in H.
  rewrite validate_type_refl in H. simpl in H.
  destruct (btype_is_incomplete_array t) eqn:Hinc; [|discriminate].
  destruct ini; [|discriminate].
  destruct t as [| | | | | elem len vol_arr | | |]; try discriminate.
  simpl in Hinc. apply andb_true_iff in Hinc. destruct Hinc as [Hlen0 Hcomp].
  apply Z.eqb_eq in Hlen0. subst len.
  repeat split; try reflexivity.
  - exists elem, vol_arr. repeat split; [exact Hcomp].
  - intro cce. simpl. lia.
Qed.

Theorem validate_global_checked_rejects_incomplete_array_with_init :
  forall ptr64 md ce id elem vol ro gvol d tl,
  id > 0 ->
  let g := mk_global_var_desc id (BTarray elem 0 vol) ro gvol (d :: tl) in
  validate_global_checked ptr64 md ce g g = VErr (GlobalInitMismatch 31).
Proof.
  intros ptr64 md ce id elem vol ro gvol d tl Hpos g.
  unfold g, validate_global_checked; simpl.
  assert (Hgt : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt, Z.eqb_refl, !Bool.eqb_reflx. simpl.
  rewrite validate_type_refl. reflexivity.
Qed.

Theorem validate_var_list_rejects_incomplete_array : forall id elem vol tl1 tl2,
  id > 0 ->
  validate_var_list ((id, BTarray elem 0 vol) :: tl1) ((id, BTarray elem 0 vol) :: tl2) =
    VErr (TypeOrSignednessMismatch 12).
Proof.
  intros id elem vol tl1 tl2 Hpos.
  simpl.
  assert (Hgt : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt, Z.eqb_refl. simpl.
  rewrite validate_type_refl. reflexivity.
Qed.

Theorem validate_composites_complete_rejects_incomplete_array_field :
  forall cid is_s pk sz al fid elem vol ofs bf frest crest,
  validate_composites_complete
    (mk_comp_desc cid is_s pk sz al
      (mk_field_desc fid (BTarray elem 0 vol) ofs bf :: frest) :: crest) =
    VErr (TypeOrSignednessMismatch 13).
Proof.
  intros. reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Static union global initializers: CompCert 3.18 soundness & rejection  *)
(* ========================================================================= *)

Theorem validate_global_checked_alloc_sound_lp64 : forall md cs ce cce g1 g2,
  check_machdep md
    {| cc_ptr64 := Archi.ptr64;
       cc_big_endian := Archi.big_endian;
       cc_char_signed := cs;
       cc_align_int64 := Archi.align_int64;
       cc_align_float64 := Archi.align_float64 |} = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  validate_global_checked Archi.ptr64 md ce g1 g2 = VOk tt ->
  gv_init g1 <> nil ->
  g1 = g2 /\
  to_globvar g1 = to_globvar g2 /\
  AST.init_data_list_size (AST.gvar_init (to_globvar g1)) =
    Ctypes.sizeof cce (AST.gvar_info (to_globvar g1)) /\
  (forall (ge : Genv.t Clight.fundef Ctypes.type) m b p,
     Genv.store_init_data_list ge m b p (AST.gvar_init (to_globvar g1)) =
     Genv.store_init_data_list ge m b p (AST.gvar_init (to_globvar g2))) /\
  (forall (ge : Genv.t Clight.fundef Ctypes.type) m,
     Genv.alloc_global ge m (pos_of_z (gv_id g1), AST.Gvar (to_globvar g1)) =
     Genv.alloc_global ge m (pos_of_z (gv_id g2), AST.Gvar (to_globvar g2))).
Proof.
  intros md cs ce cce g1 g2 Hmd Hce Hval Hnonnil.
  pose proof (validate_global_checked_eq Archi.ptr64 md ce g1 g2 Hval) as Heq.
  subst g2.
  destruct g1 as [id t ro vol ini].
  destruct ini as [|d tl]; [contradiction|].
  unfold validate_global_checked in Hval; simpl in Hval.
  destruct (Z.gtb id 0 && Z.eqb id id); [|discriminate].
  rewrite !Bool.eqb_reflx in Hval. simpl in Hval.
  rewrite validate_type_refl in Hval. simpl in Hval.
  destruct (btype_complete_object t); [|discriminate].
  destruct (btype_comp_kinds_ok ce t) eqn:Hkinds; [|discriminate].
  simpl in Hval.
  destruct (validate_init_datum Archi.ptr64 d d) as [[]|]; [|discriminate].
  destruct (validate_init_list Archi.ptr64 tl tl) as [[]|]; [|discriminate].
  simpl in Hval.
  destruct (Z.gtb (cil_sizeof_type md ce t) 0); [|discriminate].
  destruct (Z.eqb (init_datum_size Archi.ptr64 d + init_list_size Archi.ptr64 tl)
                  (cil_sizeof_type md ce t)) eqn:Hsz; [|discriminate].
  apply Z.eqb_eq in Hsz.
  repeat split; try reflexivity.
  unfold to_globvar; simpl.
  change (AST.init_data_size (to_init_data d) + AST.init_data_list_size (to_init_data_list tl))
    with (AST.init_data_list_size (to_init_data_list (d :: tl))).
  rewrite <- to_init_data_list_size_agree.
  simpl. rewrite Hsz.
  eapply check_composite_env_sizeof_agree_lp64; [exact Hmd | exact Hce |].
  apply btype_comp_kinds_ok_closed; exact Hkinds.
Qed.

Theorem validate_union_global_sound : forall md cs ce cce g1 g2,
  check_machdep md
    {| cc_ptr64 := Archi.ptr64;
       cc_big_endian := Archi.big_endian;
       cc_char_signed := cs;
       cc_align_int64 := Archi.align_int64;
       cc_align_float64 := Archi.align_float64 |} = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  validate_union_global Archi.ptr64 md ce g1 g2 = VOk tt ->
  g1 = g2 /\
  to_globvar g1 = to_globvar g2 /\
  AST.gvar_readonly (to_globvar g1) = gv_readonly g1 /\
  AST.gvar_volatile (to_globvar g1) = gv_volatile g1 /\
  AST.init_data_list_size (AST.gvar_init (to_globvar g1)) =
    Ctypes.sizeof cce (AST.gvar_info (to_globvar g1)) /\
  (exists cid vol c co,
     gv_type g1 = BTunion cid vol /\
     lookup_comp ce cid = Some c /\
     cd_is_struct c = false /\
     Maps.PTree.get (pos_of_z cid) cce = Some co /\
     Ctypes.co_su co = Ctypes.Union) /\
  (forall (ge : Genv.t Clight.fundef Ctypes.type) m,
     Genv.alloc_global ge m (pos_of_z (gv_id g1), AST.Gvar (to_globvar g1)) =
     Genv.alloc_global ge m (pos_of_z (gv_id g2), AST.Gvar (to_globvar g2))).
Proof.
  intros md cs ce cce g1 g2 Hmd Hce Hval.
  unfold validate_union_global in Hval.
  destruct (gv_type g1) as [| | | | | | | cid vol |] eqn:Hty; try discriminate.
  destruct (gv_init g1) as [|d tl] eqn:Hini; try discriminate.
  assert (Hnonnil : gv_init g1 <> nil) by (rewrite Hini; discriminate).
  pose proof (validate_global_checked_alloc_sound_lp64 md cs ce cce g1 g2 Hmd Hce Hval Hnonnil)
    as [Heq [Hgv [Hsz [_ Halloc]]]].
  unfold validate_global_checked in Hval.
  rewrite Hty, Hini in Hval.
  destruct (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)); [|discriminate].
  destruct (Bool.eqb (gv_volatile g1) (gv_volatile g2)); [|discriminate].
  destruct (Bool.eqb (gv_readonly g1) (gv_readonly g2)); [|discriminate].
  destruct (validate_type (BTunion cid vol) (gv_type g2)) as [[]|]; [|discriminate].
  destruct (gv_init g2); [discriminate|].
  simpl in Hval.
  destruct (Z.gtb cid 0); [|discriminate].
  destruct (lookup_comp ce cid) as [c|] eqn:Hlu; [|discriminate].
  destruct (cd_is_struct c) eqn:Hsu; [discriminate|].
  pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
  apply check_one_composite_compcert_inv in Hone.
  destruct Hone as [co [Hget [_ [_ [Hco_su _]]]]].
  assert (Hcid : cd_id c = cid).
  { clear - Hlu. induction ce as [|hd tl_ce IH]; simpl in Hlu; [discriminate|].
    destruct (Z.eqb (cd_id hd) cid) eqn:E.
    - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
    - apply IH; exact Hlu. }
  rewrite Hcid in Hget.
  rewrite Hsu in Hco_su.
  assert (Hunion : Ctypes.co_su co = Ctypes.Union).
  { destruct (Ctypes.co_su co); [discriminate | reflexivity]. }
  repeat split; try assumption; try reflexivity.
  exists cid, vol, c, co. repeat split; assumption.
Qed.

Theorem validate_union_global_rejects_wrong_size :
  forall ptr64 md ce id cid c ro vol ini,
  id > 0 ->
  cid > 0 ->
  lookup_comp ce cid = Some c ->
  cd_is_struct c = false ->
  cd_sizeof c > 0 ->
  ini <> nil ->
  init_list_wf ptr64 ini = true ->
  init_list_size ptr64 ini <> cd_sizeof c ->
  let g := mk_global_var_desc id (BTunion cid vol) ro vol ini in
  validate_union_global ptr64 md ce g g = VErr (GlobalInitMismatch 34).
Proof.
  intros ptr64 md ce id cid c ro vol ini Hid Hcid Hlu Hsu Hcsz Hnonnil Hwf Hneq g.
  destruct ini as [|d tl]; [contradiction|].
  unfold g, validate_union_global, validate_global_checked; simpl.
  assert (Hgt_id : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  assert (Hgt_cid : Z.gtb cid 0 = true) by (apply Z.gtb_lt; lia).
  assert (Hgt_sz : Z.gtb (cd_sizeof c) 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt_id, Z.eqb_refl, !Bool.eqb_reflx. simpl.
  rewrite validate_type_refl. simpl.
  rewrite Hgt_cid, Hlu, Hsu. simpl.
  pose proof (validate_init_list_refl_of_wf ptr64 (d :: tl) Hwf) as Hvil.
  simpl in Hvil.
  destruct (validate_init_datum ptr64 d d) as [[]|]; [|discriminate].
  simpl in Hvil. rewrite Hvil. simpl.
  rewrite Hgt_sz. simpl.
  destruct (Z.eqb (init_datum_size ptr64 d + init_list_size ptr64 tl) (cd_sizeof c)) eqn:E.
  - apply Z.eqb_eq in E. simpl in Hneq. contradiction.
  - reflexivity.
Qed.

Theorem validate_union_global_rejects_padding_or_value_mismatch :
  forall ptr64 md ce id cid c ro vol d1 d2 tl1 tl2,
  id > 0 ->
  cid > 0 ->
  lookup_comp ce cid = Some c ->
  cd_is_struct c = false ->
  init_list_wf ptr64 (d1 :: tl1) = true ->
  init_list_wf ptr64 (d2 :: tl2) = true ->
  d1 :: tl1 <> d2 :: tl2 ->
  let g1 := mk_global_var_desc id (BTunion cid vol) ro vol (d1 :: tl1) in
  let g2 := mk_global_var_desc id (BTunion cid vol) ro vol (d2 :: tl2) in
  validate_union_global ptr64 md ce g1 g2 = VErr (GlobalInitMismatch 3).
Proof.
  intros ptr64 md ce id cid c ro vol d1 d2 tl1 tl2 Hid Hcid Hlu Hsu Hwf1 Hwf2 Hneq g1 g2.
  unfold g1, g2, validate_union_global, validate_global_checked; simpl.
  assert (Hgt_id : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  assert (Hgt_cid : Z.gtb cid 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hgt_id, Z.eqb_refl, !Bool.eqb_reflx. simpl.
  rewrite validate_type_refl. simpl.
  rewrite Hgt_cid, Hlu, Hsu. simpl.
  assert (Herr : validate_init_list ptr64 (d1 :: tl1) (d2 :: tl2) = VErr (GlobalInitMismatch 3)).
  { clear - Hwf1 Hwf2 Hneq.
    revert Hwf1 Hwf2 Hneq.
    generalize (d1 :: tl1) as l1, (d2 :: tl2) as l2.
    induction l1 as [|a1 r1 IH]; intros [|a2 r2] Hwf1 Hwf2 Hneq; try (exfalso; apply Hneq; reflexivity);
      try reflexivity.
    unfold init_list_wf in Hwf1, Hwf2; simpl in Hwf1, Hwf2.
    apply andb_true_iff in Hwf1; destruct Hwf1 as [Ha1 Hr1].
    apply andb_true_iff in Hwf2; destruct Hwf2 as [Ha2 Hr2].
    assert (Hc1 : check_init_datum_wf ptr64 a1 = VOk tt).
    { destruct a1; unfold check_init_datum_wf; simpl in *; try (rewrite Ha1; reflexivity).
      apply andb_true_iff in Ha1; destruct Ha1 as [H1 Ho2];
      apply andb_true_iff in H1; destruct H1 as [Hs Ho1];
      rewrite Hs, Ho1, Ho2; reflexivity. }
    assert (Hc2 : check_init_datum_wf ptr64 a2 = VOk tt).
    { destruct a2; unfold check_init_datum_wf; simpl in *; try (rewrite Ha2; reflexivity).
      apply andb_true_iff in Ha2; destruct Ha2 as [H1 Ho2];
      apply andb_true_iff in H1; destruct H1 as [Hs Ho1];
      rewrite Hs, Ho1, Ho2; reflexivity. }
    simpl. unfold validate_init_datum, vbind.
    rewrite Hc1, Hc2.
    destruct (init_datum_eqb a1 a2) eqn:Ea.
    - apply init_datum_eqb_eq in Ea; subst a2.
      apply IH; [exact Hr1 | exact Hr2 | intro Hr; apply Hneq; subst; reflexivity].
    - reflexivity. }
  simpl in Herr.
  destruct (validate_init_datum ptr64 d1 d2) as [[]|] eqn:Hd.
  - simpl in Herr. rewrite Herr. reflexivity.
  - inversion Herr; subst. reflexivity.
Qed.
