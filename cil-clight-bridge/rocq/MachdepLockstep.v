(** * MachdepLockstep: Decidable ABI/machdep and composite-layout lockstep
      checker proved directly against upstream CompCert 3.18 Ctypes.

    Directly imports upstream compcert.cfrontend.Ctypes and compcert.x86_64.Archi
    (zero manual CompCert mirrors). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Maps Coqlib.
From compcert.common Require Import AST Errors.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes.
From CilClightBridge Require Import CilBridgeTypes.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Direct bridge from CilBridgeTypes to upstream CompCert 3.18 Ctypes     *)
(* ========================================================================= *)

Definition pos_of_z (z : Z) : positive :=
  match z with
  | Zpos p => p
  | _ => xH
  end.

Lemma pos_of_z_inj : forall z1 z2,
  z1 > 0 -> z2 > 0 -> pos_of_z z1 = pos_of_z z2 -> z1 = z2.
Proof.
  intros z1 z2 H1 H2 Heq.
  destruct z1; try lia; destruct z2; try lia.
  simpl in Heq. subst. reflexivity.
Qed.

Definition to_intsize (sz : bintsize) : Ctypes.intsize :=
  match sz with
  | BI8 => Ctypes.I8
  | BI16 => Ctypes.I16
  | BI32 => Ctypes.I32
  | BIBool => Ctypes.IBool
  end.

Definition to_signedness (sg : bsignedness) : Ctypes.signedness :=
  match sg with
  | BSigned => Ctypes.Signed
  | BUnsigned => Ctypes.Unsigned
  end.

Definition to_floatsize (fsz : bfloatsize) : Ctypes.floatsize :=
  match fsz with
  | BF32 => Ctypes.F32
  | BF64 => Ctypes.F64
  end.

Definition to_attr (vol : bool) : Ctypes.attr :=
  {| Ctypes.attr_volatile := vol; Ctypes.attr_alignas := None |}.

Fixpoint to_ctype (t : btype) : Ctypes.type :=
  match t with
  | BTvoid => Ctypes.Tvoid
  | BTint sz sg v => Ctypes.Tint (to_intsize sz) (to_signedness sg) (to_attr v)
  | BTlong sg v => Ctypes.Tlong (to_signedness sg) (to_attr v)
  | BTfloat fsz v => Ctypes.Tfloat (to_floatsize fsz) (to_attr v)
  | BTpointer p v => Ctypes.Tpointer (to_ctype p) (to_attr v)
  | BTarray e n v => Ctypes.Tarray (to_ctype e) n (to_attr v)
  | BTstruct cid v => Ctypes.Tstruct (pos_of_z cid) (to_attr v)
  | BTunion cid v => Ctypes.Tunion (pos_of_z cid) (to_attr v)
  | BTfunction args res =>
      Ctypes.Tfunction (map to_ctype args) (to_ctype res) AST.cc_default
  end.

Definition x86_64_linux_compcert_cfg : compcert_target_cfg :=
  {| cc_ptr64 := Archi.ptr64;
     cc_big_endian := Archi.big_endian;
     cc_char_signed := true;
     cc_align_int64 := Archi.align_int64;
     cc_align_float64 := Archi.align_float64 |}.

Definition x86_64_linux_cil_machdep : cil_machdep :=
  {| md_ptr_size := 8;
     md_big_endian := false;
     md_char_signed := true;
     md_sizeof_short := 2;
     md_sizeof_int := 4;
     md_sizeof_long := 8;
     md_sizeof_longlong := 8;
     md_sizeof_float := 4;
     md_sizeof_double := 8;
     md_alignof_short := 2;
     md_alignof_int := 4;
     md_alignof_long := 8;
     md_alignof_longlong := 8;
     md_alignof_float := 4;
     md_alignof_double := 8;
     md_alignof_ptr := 8 |}.

(* CompCert 3.18 LP64 little-endian cross targets with unsigned plain char:
   aarch64-linux (ARM64) and riscv64-linux (RISC-V 64). Both share the exact
   LP64 8-byte pointer/long and 64-bit alignment constants of CompCert Archi
   while setting cc_char_signed = false (plain char is unsigned per AAPCS64
   and the RISC-V psABI). *)
Definition aarch64_linux_compcert_cfg : compcert_target_cfg :=
  {| cc_ptr64 := Archi.ptr64;
     cc_big_endian := Archi.big_endian;
     cc_char_signed := false;
     cc_align_int64 := Archi.align_int64;
     cc_align_float64 := Archi.align_float64 |}.

Definition aarch64_linux_cil_machdep : cil_machdep :=
  {| md_ptr_size := 8;
     md_big_endian := false;
     md_char_signed := false;
     md_sizeof_short := 2;
     md_sizeof_int := 4;
     md_sizeof_long := 8;
     md_sizeof_longlong := 8;
     md_sizeof_float := 4;
     md_sizeof_double := 8;
     md_alignof_short := 2;
     md_alignof_int := 4;
     md_alignof_long := 8;
     md_alignof_longlong := 8;
     md_alignof_float := 4;
     md_alignof_double := 8;
     md_alignof_ptr := 8 |}.

Definition riscv64_linux_compcert_cfg : compcert_target_cfg :=
  {| cc_ptr64 := Archi.ptr64;
     cc_big_endian := Archi.big_endian;
     cc_char_signed := false;
     cc_align_int64 := Archi.align_int64;
     cc_align_float64 := Archi.align_float64 |}.

Definition riscv64_linux_cil_machdep : cil_machdep :=
  {| md_ptr_size := 8;
     md_big_endian := false;
     md_char_signed := false;
     md_sizeof_short := 2;
     md_sizeof_int := 4;
     md_sizeof_long := 8;
     md_sizeof_longlong := 8;
     md_sizeof_float := 4;
     md_sizeof_double := 8;
     md_alignof_short := 2;
     md_alignof_int := 4;
     md_alignof_long := 8;
     md_alignof_longlong := 8;
     md_alignof_float := 4;
     md_alignof_double := 8;
     md_alignof_ptr := 8 |}.

Definition cil_ikind_to_btype (md : cil_machdep) (k : cil_ikind) (vol : bool) : btype :=
  match k with
  | CKBool => BTint BIBool BUnsigned vol
  | CKChar => BTint BI8 (if md_char_signed md then BSigned else BUnsigned) vol
  | CKSChar => BTint BI8 BSigned vol
  | CKUChar => BTint BI8 BUnsigned vol
  | CKShort => BTint BI16 BSigned vol
  | CKUShort => BTint BI16 BUnsigned vol
  | CKInt => BTint BI32 BSigned vol
  | CKUInt => BTint BI32 BUnsigned vol
  | CKLong =>
      if Z.eqb (md_sizeof_long md) 8 then BTlong BSigned vol else BTint BI32 BSigned vol
  | CKULong =>
      if Z.eqb (md_sizeof_long md) 8 then BTlong BUnsigned vol else BTint BI32 BUnsigned vol
  | CKLongLong => BTlong BSigned vol
  | CKULongLong => BTlong BUnsigned vol
  end.

Definition cil_ikind_signed (md : cil_machdep) (k : cil_ikind) : bool :=
  match k with
  | CKBool | CKUChar | CKUShort | CKUInt | CKULong | CKULongLong => false
  | CKChar => md_char_signed md
  | CKSChar | CKShort | CKInt | CKLong | CKLongLong => true
  end.

Definition ctype_signed (t : Ctypes.type) : option bool :=
  match t with
  | Ctypes.Tint Ctypes.IBool _ _ => Some false
  | Ctypes.Tint _ Ctypes.Signed _ => Some true
  | Ctypes.Tint _ Ctypes.Unsigned _ => Some false
  | Ctypes.Tlong Ctypes.Signed _ => Some true
  | Ctypes.Tlong Ctypes.Unsigned _ => Some false
  | _ => None
  end.

(* ========================================================================= *)
(* 2. Decidable machdep lockstep checker                                     *)
(* ========================================================================= *)

Definition expected_ptr_size (cfg : compcert_target_cfg) : Z :=
  if cc_ptr64 cfg then 8 else 4.

Definition check_machdep (md : cil_machdep) (cfg : compcert_target_cfg)
  : validation_result unit :=
  if negb (Z.eqb (md_ptr_size md) (expected_ptr_size cfg)) then
    VErr (MachdepMismatch 1)
  else if negb (Bool.eqb (md_big_endian md) (cc_big_endian cfg)) then
    VErr (MachdepMismatch 2)
  else if negb (Bool.eqb (md_char_signed md) (cc_char_signed cfg)) then
    VErr (MachdepMismatch 3)
  else if negb (Z.eqb (md_sizeof_short md) 2 && Z.eqb (md_alignof_short md) 2) then
    VErr (MachdepMismatch 4)
  else if negb (Z.eqb (md_sizeof_int md) 4 && Z.eqb (md_alignof_int md) 4) then
    VErr (MachdepMismatch 5)
  else if negb (Z.eqb (md_sizeof_long md) (expected_ptr_size cfg) &&
                Z.eqb (md_alignof_long md) (expected_ptr_size cfg)) then
    VErr (MachdepMismatch 6)
  else if negb (Z.eqb (md_sizeof_longlong md) 8 &&
                Z.eqb (md_alignof_longlong md) (cc_align_int64 cfg)) then
    VErr (MachdepMismatch 7)
  else if negb (Z.eqb (md_sizeof_float md) 4 && Z.eqb (md_alignof_float md) 4) then
    VErr (MachdepMismatch 8)
  else if negb (Z.eqb (md_sizeof_double md) 8 &&
                Z.eqb (md_alignof_double md) (cc_align_float64 cfg)) then
    VErr (MachdepMismatch 9)
  else if negb (Z.eqb (md_alignof_ptr md) (expected_ptr_size cfg)) then
    VErr (MachdepMismatch 10)
  else
    VOk tt.

(* ========================================================================= *)
(* 3. CIL sizeof / alignof and composite environment checkers                *)
(* ========================================================================= *)

Fixpoint lookup_comp (ce : list comp_desc) (cid : Z) : option comp_desc :=
  match ce with
  | nil => None
  | c :: tl => if Z.eqb (cd_id c) cid then Some c else lookup_comp tl cid
  end.

Fixpoint lookup_field (fs : list field_desc) (fid : Z) : option field_desc :=
  match fs with
  | nil => None
  | f :: tl => if Z.eqb (fd_id f) fid then Some f else lookup_field tl fid
  end.

Fixpoint cil_sizeof_type (md : cil_machdep) (ce : list comp_desc) (t : btype) : Z :=
  match t with
  | BTvoid => 1
  | BTint BI8 _ _ => 1
  | BTint BIBool _ _ => 1
  | BTint BI16 _ _ => md_sizeof_short md
  | BTint BI32 _ _ => md_sizeof_int md
  | BTlong _ _ => md_sizeof_longlong md
  | BTfloat BF32 _ => md_sizeof_float md
  | BTfloat BF64 _ => md_sizeof_double md
  | BTpointer _ _ => md_ptr_size md
  | BTarray elem n _ => cil_sizeof_type md ce elem * Z.max 0 n
  | BTstruct cid _ | BTunion cid _ =>
      match lookup_comp ce cid with
      | Some c => cd_sizeof c
      | None => 0
      end
  | BTfunction _ _ => 1
  end.

Fixpoint cil_alignof_type (md : cil_machdep) (ce : list comp_desc) (t : btype) : Z :=
  match t with
  | BTvoid => 1
  | BTint BI8 _ _ => 1
  | BTint BIBool _ _ => 1
  | BTint BI16 _ _ => md_alignof_short md
  | BTint BI32 _ _ => md_alignof_int md
  | BTlong _ _ => md_alignof_longlong md
  | BTfloat BF32 _ => md_alignof_float md
  | BTfloat BF64 _ => md_alignof_double md
  | BTpointer _ _ => md_alignof_ptr md
  | BTarray elem _ _ => cil_alignof_type md ce elem
  | BTstruct cid _ | BTunion cid _ =>
      match lookup_comp ce cid with
      | Some c => cd_alignof c
      | None => 1
      end
  | BTfunction _ _ => 1
  end.

(* Extractable composite checker comparing CIL comp_desc list against Clight comp_desc list *)
Fixpoint check_fields_pair (fs1 fs2 : list field_desc) : validation_result unit :=
  match fs1, fs2 with
  | nil, nil => VOk tt
  | f1 :: t1, f2 :: t2 =>
      if fd_is_bitfield f1 || fd_is_bitfield f2 then
        VErr (BitfieldUnsupported (fd_id f1))
      else if negb (Z.gtb (fd_id f1) 0 && Z.eqb (fd_id f1) (fd_id f2)) then
        VErr (MachdepMismatch 21)
      else if negb (Z.eqb (fd_offset f1) (fd_offset f2)) then
        VErr (MachdepMismatch 22)
      else if negb (btype_eqb (fd_type f1) (fd_type f2)) then
        if btype_eqb (btype_strip_volatile (fd_type f1))
                     (btype_strip_volatile (fd_type f2)) then
          VErr (VolatileMismatch (fd_id f1))
        else
          VErr (TypeOrSignednessMismatch (fd_id f1))
      else
        check_fields_pair t1 t2
  | _, _ => VErr (MachdepMismatch 23)
  end.

Definition check_composite_pair (c1 c2 : comp_desc) : validation_result unit :=
  if cd_packed c1 || cd_packed c2 then
    VErr (BitfieldUnsupported (cd_id c1))
  else if negb (Z.gtb (cd_id c1) 0 && Z.eqb (cd_id c1) (cd_id c2)) then
    VErr (MachdepMismatch 24)
  else if negb (Bool.eqb (cd_is_struct c1) (cd_is_struct c2)) then
    VErr (MachdepMismatch 25)
  else if negb (Z.eqb (cd_sizeof c1) (cd_sizeof c2)) then
    VErr (MachdepMismatch 26)
  else if negb (Z.eqb (cd_alignof c1) (cd_alignof c2)) then
    VErr (MachdepMismatch 27)
  else
    check_fields_pair (cd_fields c1) (cd_fields c2).

Fixpoint has_comp_id (cid : Z) (ce : list comp_desc) : bool :=
  match ce with
  | nil => false
  | c :: tl => Z.eqb (cd_id c) cid || has_comp_id cid tl
  end.

Fixpoint no_dup_comp_ids (ce : list comp_desc) : bool :=
  match ce with
  | nil => true
  | c :: tl => negb (has_comp_id (cd_id c) tl) && no_dup_comp_ids tl
  end.

Fixpoint check_composite_env_list_pair (ce1 ce2 : list comp_desc) : validation_result unit :=
  match ce1, ce2 with
  | nil, nil => VOk tt
  | c1 :: t1, c2 :: t2 =>
      vbind (check_composite_pair c1 c2) (fun _ => check_composite_env_list_pair t1 t2)
  | _, _ => VErr (MachdepMismatch 28)
  end.

Definition check_composite_env_list (ce1 ce2 : list comp_desc) : validation_result unit :=
  if negb (no_dup_comp_ids ce1) then
    VErr (MachdepMismatch 29)
  else
    check_composite_env_list_pair ce1 ce2.

(* Direct CompCert Ctypes.composite_env checker *)
Definition su_eqb (b : bool) (su : Ctypes.struct_or_union) : bool :=
  match b, su with
  | true, Ctypes.Struct => true
  | false, Ctypes.Union => true
  | _, _ => false
  end.

Fixpoint check_fields_against_compcert (cce : Ctypes.composite_env)
  (ms : Ctypes.members) (fs : list field_desc) : validation_result unit :=
  match fs with
  | nil => VOk tt
  | f :: tl =>
      if fd_is_bitfield f then
        VErr (BitfieldUnsupported (fd_id f))
      else if negb (Z.gtb (fd_id f) 0) then
        VErr (MachdepMismatch 30)
      else
        match Ctypes.field_offset cce (pos_of_z (fd_id f)) ms with
        | Errors.OK (ofs, Ctypes.Full) =>
            if Z.eqb ofs (fd_offset f) then
              check_fields_against_compcert cce ms tl
            else
              VErr (MachdepMismatch 31)
        | Errors.OK (_, Ctypes.Bits _ _ _ _) =>
            VErr (BitfieldUnsupported (fd_id f))
        | Errors.Error _ =>
            VErr (MachdepMismatch 32)
        end
  end.

Definition check_one_composite_compcert (cce : Ctypes.composite_env) (c : comp_desc)
  : validation_result unit :=
  if cd_packed c then
    VErr (BitfieldUnsupported (cd_id c))
  else if negb (Z.gtb (cd_id c) 0) then
    VErr (MachdepMismatch 33)
  else
    match Maps.PTree.get (pos_of_z (cd_id c)) cce with
    | None => VErr (MachdepMismatch 34)
    | Some co =>
        if negb (su_eqb (cd_is_struct c) (Ctypes.co_su co)) then
          VErr (MachdepMismatch 35)
        else if negb (Z.eqb (cd_sizeof c) (Ctypes.co_sizeof co)) then
          VErr (MachdepMismatch 36)
        else if negb (Z.eqb (cd_alignof c) (Ctypes.co_alignof co)) then
          VErr (MachdepMismatch 37)
        else
          check_fields_against_compcert cce (Ctypes.co_members co) (cd_fields c)
    end.

Fixpoint check_composite_env (ce : list comp_desc) (cce : Ctypes.composite_env)
  : validation_result unit :=
  match ce with
  | nil => VOk tt
  | c :: tl =>
      vbind (check_one_composite_compcert cce c) (fun _ => check_composite_env tl cce)
  end.

Definition check_composite_env_complete (ce : list comp_desc) (cce : Ctypes.composite_env)
  : validation_result unit :=
  if negb (no_dup_comp_ids ce) then
    VErr (MachdepMismatch 38)
  else
    vbind (check_composite_env ce cce) (fun _ =>
      if forallb (fun p => has_comp_id (Z.pos (fst p)) ce) (Maps.PTree.elements cce) then
        VOk tt
      else
        VErr (MachdepMismatch 39)).

(* Predicate: every struct/union id referenced in t is resolved in ce *)
Fixpoint btype_composites_closed (ce : list comp_desc) (t : btype) : Prop :=
  match t with
  | BTarray elem _ _ => btype_composites_closed ce elem
  | BTstruct cid _ | BTunion cid _ =>
      exists c, lookup_comp ce cid = Some c
  | _ => True
  end.

(* ========================================================================= *)
(* 4. Soundness theorems against upstream CompCert 3.18 Ctypes               *)
(* ========================================================================= *)

Theorem check_machdep_x86_64_ok :
  check_machdep x86_64_linux_cil_machdep x86_64_linux_compcert_cfg = VOk tt.
Proof.
  reflexivity.
Qed.

Lemma check_machdep_x86_64_inv : forall md,
  check_machdep md x86_64_linux_compcert_cfg = VOk tt ->
  md_ptr_size md = 8 /\
  md_big_endian md = false /\
  md_char_signed md = true /\
  md_sizeof_short md = 2 /\ md_alignof_short md = 2 /\
  md_sizeof_int md = 4 /\ md_alignof_int md = 4 /\
  md_sizeof_long md = 8 /\ md_alignof_long md = 8 /\
  md_sizeof_longlong md = 8 /\ md_alignof_longlong md = 8 /\
  md_sizeof_float md = 4 /\ md_alignof_float md = 4 /\
  md_sizeof_double md = 8 /\ md_alignof_double md = 8 /\
  md_alignof_ptr md = 8.
Proof.
  intros md H.
  unfold check_machdep, x86_64_linux_compcert_cfg, expected_ptr_size in H.
  cbn [cc_ptr64 cc_big_endian cc_char_signed cc_align_int64 cc_align_float64] in H.
  change Archi.ptr64 with true in H.
  change Archi.big_endian with false in H.
  change Archi.align_int64 with 8 in H.
  change Archi.align_float64 with 8 in H.
  cbv iota beta in H.
  destruct (Z.eqb (md_ptr_size md) 8) eqn:E1; [|discriminate].
  destruct (Bool.eqb (md_big_endian md) false) eqn:E2; [|discriminate].
  destruct (Bool.eqb (md_char_signed md) true) eqn:E3; [|discriminate].
  destruct (Z.eqb (md_sizeof_short md) 2 && Z.eqb (md_alignof_short md) 2) eqn:E4; [|discriminate].
  destruct (Z.eqb (md_sizeof_int md) 4 && Z.eqb (md_alignof_int md) 4) eqn:E5; [|discriminate].
  destruct (Z.eqb (md_sizeof_long md) 8 && Z.eqb (md_alignof_long md) 8) eqn:E6; [|discriminate].
  destruct (Z.eqb (md_sizeof_longlong md) 8 && Z.eqb (md_alignof_longlong md) 8) eqn:E7; [|discriminate].
  destruct (Z.eqb (md_sizeof_float md) 4 && Z.eqb (md_alignof_float md) 4) eqn:E8; [|discriminate].
  destruct (Z.eqb (md_sizeof_double md) 8 && Z.eqb (md_alignof_double md) 8) eqn:E9; [|discriminate].
  destruct (Z.eqb (md_alignof_ptr md) 8) eqn:E10; [|discriminate].
  apply Z.eqb_eq in E1. apply Bool.eqb_prop in E2. apply Bool.eqb_prop in E3.
  apply andb_true_iff in E4; destruct E4 as [E4a E4b]; apply Z.eqb_eq in E4a; apply Z.eqb_eq in E4b.
  apply andb_true_iff in E5; destruct E5 as [E5a E5b]; apply Z.eqb_eq in E5a; apply Z.eqb_eq in E5b.
  apply andb_true_iff in E6; destruct E6 as [E6a E6b]; apply Z.eqb_eq in E6a; apply Z.eqb_eq in E6b.
  apply andb_true_iff in E7; destruct E7 as [E7a E7b]; apply Z.eqb_eq in E7a; apply Z.eqb_eq in E7b.
  apply andb_true_iff in E8; destruct E8 as [E8a E8b]; apply Z.eqb_eq in E8a; apply Z.eqb_eq in E8b.
  apply andb_true_iff in E9; destruct E9 as [E9a E9b]; apply Z.eqb_eq in E9a; apply Z.eqb_eq in E9b.
  apply Z.eqb_eq in E10.
  repeat split; assumption.
Qed.

Theorem check_machdep_char_signed_agree : forall md vol,
  check_machdep md x86_64_linux_compcert_cfg = VOk tt ->
  md_char_signed md = true /\
  to_ctype (cil_ikind_to_btype md CKChar vol) =
    Ctypes.Tint Ctypes.I8 Ctypes.Signed (to_attr vol).
Proof.
  intros md vol H.
  apply check_machdep_x86_64_inv in H.
  destruct H as [_ [_ [Hcs _]]].
  split; [exact Hcs|].
  unfold cil_ikind_to_btype. rewrite Hcs. reflexivity.
Qed.

Theorem check_machdep_ikind_signedness_agree : forall md k vol,
  check_machdep md x86_64_linux_compcert_cfg = VOk tt ->
  ctype_signed (to_ctype (cil_ikind_to_btype md k vol)) = Some (cil_ikind_signed md k).
Proof.
  intros md k vol H.
  apply check_machdep_x86_64_inv in H.
  destruct H as [_ [_ [Hcs [_ [_ [_ [_ [Hsl _]]]]]]]].
  destruct k; simpl; try rewrite Hcs; try rewrite Hsl; reflexivity.
Qed.

Lemma lookup_comp_check_ok : forall ce cce cid c,
  check_composite_env ce cce = VOk tt ->
  lookup_comp ce cid = Some c ->
  check_one_composite_compcert cce c = VOk tt.
Proof.
  induction ce as [|hd tl IH]; intros cce cid c Hchk Hlu.
  - simpl in Hlu. discriminate.
  - simpl in Hchk, Hlu.
    destruct (check_one_composite_compcert cce hd) as [[]|] eqn:Ehd; [|discriminate].
    destruct (Z.eqb (cd_id hd) cid) eqn:Eid.
    + inversion Hlu; subst. exact Ehd.
    + eapply IH; eassumption.
Qed.

Lemma check_one_composite_compcert_inv : forall cce c,
  check_one_composite_compcert cce c = VOk tt ->
  exists co,
    Maps.PTree.get (pos_of_z (cd_id c)) cce = Some co /\
    cd_packed c = false /\
    cd_id c > 0 /\
    su_eqb (cd_is_struct c) (Ctypes.co_su co) = true /\
    cd_sizeof c = Ctypes.co_sizeof co /\
    cd_alignof c = Ctypes.co_alignof co /\
    check_fields_against_compcert cce (Ctypes.co_members co) (cd_fields c) = VOk tt.
Proof.
  intros cce c H.
  unfold check_one_composite_compcert in H.
  destruct (cd_packed c) eqn:Epk; try discriminate.
  destruct (Z.gtb (cd_id c) 0) eqn:Eid; try discriminate.
  destruct (Maps.PTree.get (pos_of_z (cd_id c)) cce) as [co|] eqn:Eget; try discriminate.
  destruct (su_eqb (cd_is_struct c) (Ctypes.co_su co)) eqn:Esu; try discriminate.
  destruct (Z.eqb (cd_sizeof c) (Ctypes.co_sizeof co)) eqn:Esz; try discriminate.
  destruct (Z.eqb (cd_alignof c) (Ctypes.co_alignof co)) eqn:Eal; try discriminate.
  exists co.
  apply Z.gtb_lt in Eid. apply Z.eqb_eq in Esz. apply Z.eqb_eq in Eal.
  repeat split; try assumption; lia.
Qed.

Theorem check_composite_env_sizeof_agree : forall md ce cce t,
  check_machdep md x86_64_linux_compcert_cfg = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_sizeof_type md ce t = Ctypes.sizeof cce (to_ctype t).
Proof.
  intros md ce cce t Hmd Hce.
  apply check_machdep_x86_64_inv in Hmd.
  destruct Hmd as [Hp [_ [_ [Hs [_ [Hi [_ [_ [_ [Hll [_ [Hf [_ [Hd _]]]]]]]]]]]]]].
  induction t; intro Hcl; simpl; try reflexivity.
  - destruct sz; simpl; congruence.
  - exact Hll.
  - destruct fsz; simpl; congruence.
  - change Archi.ptr64 with true. simpl. exact Hp.
  - simpl in Hcl. rewrite (IHt Hcl). reflexivity.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [Hsz _]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hsz.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [Hsz _]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hsz.
Qed.

Theorem check_composite_env_alignof_agree : forall md ce cce t,
  check_machdep md x86_64_linux_compcert_cfg = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_alignof_type md ce t = Ctypes.alignof cce (to_ctype t).
Proof.
  intros md ce cce t Hmd Hce.
  apply check_machdep_x86_64_inv in Hmd.
  destruct Hmd as [_ [_ [_ [_ [Has [_ [Hai [_ [_ [_ [Hall [_ [Haf [_ [Had Hap]]]]]]]]]]]]]]].
  induction t; intro Hcl; simpl; unfold Ctypes.align_attr; simpl; try reflexivity.
  - destruct sz; simpl; congruence.
  - change Archi.align_int64 with 8. exact Hall.
  - destruct fsz; simpl; change Archi.align_float64 with 8; congruence.
  - change Archi.ptr64 with true. simpl. exact Hap.
  - simpl in Hcl. rewrite (IHt Hcl). reflexivity.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [_ [Hal _]]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hal.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [_ [Hal _]]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hal.
Qed.

Lemma check_fields_compcert_in : forall cce ms fs f,
  check_fields_against_compcert cce ms fs = VOk tt ->
  In f fs ->
  fd_is_bitfield f = false /\
  fd_id f > 0 /\
  Ctypes.field_offset cce (pos_of_z (fd_id f)) ms = Errors.OK (fd_offset f, Ctypes.Full).
Proof.
  induction fs as [|hd tl IH]; intros f Hchk Hin.
  - inversion Hin.
  - simpl in Hchk.
    destruct (fd_is_bitfield hd) eqn:Ebf; try discriminate.
    destruct (Z.gtb (fd_id hd) 0) eqn:Eid; try discriminate.
    destruct (Ctypes.field_offset cce (pos_of_z (fd_id hd)) ms) as [[ofs bf]|] eqn:Efo; try discriminate.
    destruct bf; try discriminate.
    destruct (Z.eqb ofs (fd_offset hd)) eqn:Eofs; try discriminate.
    destruct Hin as [Heq | Htl].
    + subst. apply Z.gtb_lt in Eid. apply Z.eqb_eq in Eofs. subst.
      repeat split; try assumption; lia.
    + apply IH; assumption.
Qed.

Theorem check_composite_env_field_offset_agree : forall ce cce cid c f,
  check_composite_env ce cce = VOk tt ->
  lookup_comp ce cid = Some c ->
  In f (cd_fields c) ->
  exists co,
    Maps.PTree.get (pos_of_z cid) cce = Some co /\
    fd_is_bitfield f = false /\
    Ctypes.field_offset cce (pos_of_z (fd_id f)) (Ctypes.co_members co) =
      Errors.OK (fd_offset f, Ctypes.Full).
Proof.
  intros ce cce cid c f Hce Hlu Hin.
  pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
  apply check_one_composite_compcert_inv in Hone.
  destruct Hone as [co [Hget [_ [_ [_ [_ [_ Hfs]]]]]]].
  assert (Hcid : cd_id c = cid).
  { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
    destruct (Z.eqb (cd_id hd) cid) eqn:E.
    - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
    - apply IH; exact Hlu. }
  rewrite Hcid in Hget.
  pose proof (check_fields_compcert_in cce (Ctypes.co_members co) (cd_fields c) f Hfs Hin)
    as [Hbf [_ Hfo]].
  exists co. repeat split; assumption.
Qed.

Theorem check_machdep_rejects_unsigned_char :
  let md_uchar := {|
    md_ptr_size := 8; md_big_endian := false; md_char_signed := false;
    md_sizeof_short := 2; md_sizeof_int := 4; md_sizeof_long := 8;
    md_sizeof_longlong := 8; md_sizeof_float := 4; md_sizeof_double := 8;
    md_alignof_short := 2; md_alignof_int := 4; md_alignof_long := 8;
    md_alignof_longlong := 8; md_alignof_float := 4; md_alignof_double := 8;
    md_alignof_ptr := 8 |} in
  check_machdep md_uchar x86_64_linux_compcert_cfg = VErr (MachdepMismatch 3).
Proof.
  reflexivity.
Qed.

Theorem check_machdep_rejects_32bit :
  let md_32 := {|
    md_ptr_size := 4; md_big_endian := false; md_char_signed := true;
    md_sizeof_short := 2; md_sizeof_int := 4; md_sizeof_long := 4;
    md_sizeof_longlong := 8; md_sizeof_float := 4; md_sizeof_double := 8;
    md_alignof_short := 2; md_alignof_int := 4; md_alignof_long := 4;
    md_alignof_longlong := 4; md_alignof_float := 4; md_alignof_double := 4;
    md_alignof_ptr := 4 |} in
  check_machdep md_32 x86_64_linux_compcert_cfg = VErr (MachdepMismatch 1).
Proof.
  reflexivity.
Qed.

Theorem check_composite_rejects_packed : forall c1 c2,
  cd_packed c1 = true ->
  check_composite_pair c1 c2 = VErr (BitfieldUnsupported (cd_id c1)).
Proof.
  intros c1 c2 H. unfold check_composite_pair. rewrite H. reflexivity.
Qed.

Theorem check_composite_rejects_bitfield : forall f1 f2 t1 t2,
  fd_is_bitfield f1 = true ->
  check_fields_pair (f1 :: t1) (f2 :: t2) = VErr (BitfieldUnsupported (fd_id f1)).
Proof.
  intros f1 f2 t1 t2 H. simpl. rewrite H. reflexivity.
Qed.

Lemma has_comp_id_lookup : forall cid ce,
  has_comp_id cid ce = true ->
  exists c, lookup_comp ce cid = Some c.
Proof.
  intros cid ce. induction ce as [|hd tl IH]; simpl; intro H.
  - discriminate.
  - destruct (Z.eqb (cd_id hd) cid) eqn:E.
    + exists hd. reflexivity.
    + apply IH. exact H.
Qed.

Theorem check_composite_env_complete_no_extra : forall ce cce pid co,
  check_composite_env_complete ce cce = VOk tt ->
  Maps.PTree.get pid cce = Some co ->
  exists c, lookup_comp ce (Z.pos pid) = Some c.
Proof.
  intros ce cce pid co Hchk Hget.
  unfold check_composite_env_complete in Hchk.
  destruct (no_dup_comp_ids ce) eqn:Hnd; [|discriminate].
  simpl in Hchk.
  destruct (check_composite_env ce cce) as [[]|] eqn:Hce; [|discriminate].
  simpl in Hchk.
  destruct (forallb (fun p => has_comp_id (Z.pos (fst p)) ce) (Maps.PTree.elements cce))
    eqn:Hall; [|discriminate].
  apply forallb_forall with (x := (pid, co)) in Hall.
  - simpl in Hall. apply has_comp_id_lookup. exact Hall.
  - apply Maps.PTree.elements_correct. exact Hget.
Qed.

Theorem check_composite_env_list_rejects_extra_right : forall ce1 ce2 c_extra,
  length ce1 = length ce2 ->
  check_composite_env_list ce1 (ce2 ++ c_extra :: nil) = VErr (MachdepMismatch 28) \/
  check_composite_env_list ce1 (ce2 ++ c_extra :: nil) = VErr (MachdepMismatch 29) \/
  exists e, check_composite_env_list ce1 (ce2 ++ c_extra :: nil) = VErr e.
Proof.
  intros ce1 ce2 c_extra Hlen.
  unfold check_composite_env_list.
  destruct (no_dup_comp_ids ce1) eqn:Hnd.
  - clear Hnd. simpl. right; right.
    revert ce2 Hlen.
    induction ce1 as [|a t1 IH]; intros [|b t2] Hlen; simpl in *.
    + exists (MachdepMismatch 28). reflexivity.
    + discriminate.
    + discriminate.
    + destruct (check_composite_pair a b) as [[]|e] eqn:Ep.
      * simpl. apply IH. injection Hlen as Hlen'. exact Hlen'.
      * exists e. reflexivity.
  - simpl. right; left. reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Cross-architecture LP64 lockstep (aarch64-linux and riscv64-linux)     *)
(* ========================================================================= *)

Lemma check_machdep_lp64_le_inv : forall md cs,
  check_machdep md
    {| cc_ptr64 := Archi.ptr64;
       cc_big_endian := Archi.big_endian;
       cc_char_signed := cs;
       cc_align_int64 := Archi.align_int64;
       cc_align_float64 := Archi.align_float64 |} = VOk tt ->
  md_ptr_size md = 8 /\
  md_big_endian md = false /\
  md_char_signed md = cs /\
  md_sizeof_short md = 2 /\ md_alignof_short md = 2 /\
  md_sizeof_int md = 4 /\ md_alignof_int md = 4 /\
  md_sizeof_long md = 8 /\ md_alignof_long md = 8 /\
  md_sizeof_longlong md = 8 /\ md_alignof_longlong md = 8 /\
  md_sizeof_float md = 4 /\ md_alignof_float md = 4 /\
  md_sizeof_double md = 8 /\ md_alignof_double md = 8 /\
  md_alignof_ptr md = 8.
Proof.
  intros md cs H.
  unfold check_machdep, expected_ptr_size in H.
  cbn [cc_ptr64 cc_big_endian cc_char_signed cc_align_int64 cc_align_float64] in H.
  change Archi.ptr64 with true in H.
  change Archi.big_endian with false in H.
  change Archi.align_int64 with 8 in H.
  change Archi.align_float64 with 8 in H.
  cbv iota beta in H.
  destruct (Z.eqb (md_ptr_size md) 8) eqn:E1; [|discriminate].
  destruct (Bool.eqb (md_big_endian md) false) eqn:E2; [|discriminate].
  destruct (Bool.eqb (md_char_signed md) cs) eqn:E3; [|discriminate].
  destruct (Z.eqb (md_sizeof_short md) 2 && Z.eqb (md_alignof_short md) 2) eqn:E4; [|discriminate].
  destruct (Z.eqb (md_sizeof_int md) 4 && Z.eqb (md_alignof_int md) 4) eqn:E5; [|discriminate].
  destruct (Z.eqb (md_sizeof_long md) 8 && Z.eqb (md_alignof_long md) 8) eqn:E6; [|discriminate].
  destruct (Z.eqb (md_sizeof_longlong md) 8 && Z.eqb (md_alignof_longlong md) 8) eqn:E7; [|discriminate].
  destruct (Z.eqb (md_sizeof_float md) 4 && Z.eqb (md_alignof_float md) 4) eqn:E8; [|discriminate].
  destruct (Z.eqb (md_sizeof_double md) 8 && Z.eqb (md_alignof_double md) 8) eqn:E9; [|discriminate].
  destruct (Z.eqb (md_alignof_ptr md) 8) eqn:E10; [|discriminate].
  apply Z.eqb_eq in E1. apply Bool.eqb_prop in E2. apply Bool.eqb_prop in E3.
  apply andb_true_iff in E4; destruct E4 as [E4a E4b]; apply Z.eqb_eq in E4a; apply Z.eqb_eq in E4b.
  apply andb_true_iff in E5; destruct E5 as [E5a E5b]; apply Z.eqb_eq in E5a; apply Z.eqb_eq in E5b.
  apply andb_true_iff in E6; destruct E6 as [E6a E6b]; apply Z.eqb_eq in E6a; apply Z.eqb_eq in E6b.
  apply andb_true_iff in E7; destruct E7 as [E7a E7b]; apply Z.eqb_eq in E7a; apply Z.eqb_eq in E7b.
  apply andb_true_iff in E8; destruct E8 as [E8a E8b]; apply Z.eqb_eq in E8a; apply Z.eqb_eq in E8b.
  apply andb_true_iff in E9; destruct E9 as [E9a E9b]; apply Z.eqb_eq in E9a; apply Z.eqb_eq in E9b.
  apply Z.eqb_eq in E10.
  repeat split; assumption.
Qed.

Lemma check_composite_env_sizeof_agree_lp64 : forall md cs ce cce t,
  check_machdep md
    {| cc_ptr64 := Archi.ptr64;
       cc_big_endian := Archi.big_endian;
       cc_char_signed := cs;
       cc_align_int64 := Archi.align_int64;
       cc_align_float64 := Archi.align_float64 |} = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_sizeof_type md ce t = Ctypes.sizeof cce (to_ctype t).
Proof.
  intros md cs ce cce t Hmd Hce.
  apply check_machdep_lp64_le_inv in Hmd.
  destruct Hmd as [Hp [_ [_ [Hs [_ [Hi [_ [_ [_ [Hll [_ [Hf [_ [Hd _]]]]]]]]]]]]]].
  induction t; intro Hcl; simpl; try reflexivity.
  - destruct sz; simpl; congruence.
  - exact Hll.
  - destruct fsz; simpl; congruence.
  - change Archi.ptr64 with true. simpl. exact Hp.
  - simpl in Hcl. rewrite (IHt Hcl). reflexivity.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [Hsz _]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hsz.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [Hsz _]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hsz.
Qed.

Lemma check_composite_env_alignof_agree_lp64 : forall md cs ce cce t,
  check_machdep md
    {| cc_ptr64 := Archi.ptr64;
       cc_big_endian := Archi.big_endian;
       cc_char_signed := cs;
       cc_align_int64 := Archi.align_int64;
       cc_align_float64 := Archi.align_float64 |} = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_alignof_type md ce t = Ctypes.alignof cce (to_ctype t).
Proof.
  intros md cs ce cce t Hmd Hce.
  apply check_machdep_lp64_le_inv in Hmd.
  destruct Hmd as [_ [_ [_ [_ [Has [_ [Hai [_ [_ [_ [Hall [_ [Haf [_ [Had Hap]]]]]]]]]]]]]]].
  induction t; intro Hcl; simpl; unfold Ctypes.align_attr; simpl; try reflexivity.
  - destruct sz; simpl; congruence.
  - change Archi.align_int64 with 8. exact Hall.
  - destruct fsz; simpl; change Archi.align_float64 with 8; congruence.
  - change Archi.ptr64 with true. simpl. exact Hap.
  - simpl in Hcl. rewrite (IHt Hcl). reflexivity.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [_ [Hal _]]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hal.
  - simpl in Hcl. destruct Hcl as [c Hlu].
    rewrite Hlu.
    pose proof (lookup_comp_check_ok ce cce cid c Hce Hlu) as Hone.
    apply check_one_composite_compcert_inv in Hone.
    destruct Hone as [co [Hget [_ [_ [_ [_ [Hal _]]]]]]].
    assert (Hcid : cd_id c = cid).
    { clear - Hlu. induction ce as [|hd tl IH]; simpl in Hlu; [discriminate|].
      destruct (Z.eqb (cd_id hd) cid) eqn:E.
      - inversion Hlu; subst. apply Z.eqb_eq in E. exact E.
      - apply IH; exact Hlu. }
    rewrite Hcid in Hget. rewrite Hget. exact Hal.
Qed.

Theorem check_machdep_aarch64_ok :
  check_machdep aarch64_linux_cil_machdep aarch64_linux_compcert_cfg = VOk tt.
Proof.
  reflexivity.
Qed.

Theorem check_machdep_riscv64_ok :
  check_machdep riscv64_linux_cil_machdep riscv64_linux_compcert_cfg = VOk tt.
Proof.
  reflexivity.
Qed.

Theorem check_machdep_aarch64_char_unsigned_agree : forall md vol,
  check_machdep md aarch64_linux_compcert_cfg = VOk tt ->
  md_char_signed md = false /\
  to_ctype (cil_ikind_to_btype md CKChar vol) =
    Ctypes.Tint Ctypes.I8 Ctypes.Unsigned (to_attr vol).
Proof.
  intros md vol H.
  apply check_machdep_lp64_le_inv in H.
  destruct H as [_ [_ [Hcs _]]].
  split; [exact Hcs|].
  unfold cil_ikind_to_btype. rewrite Hcs. reflexivity.
Qed.

Theorem check_machdep_riscv64_char_unsigned_agree : forall md vol,
  check_machdep md riscv64_linux_compcert_cfg = VOk tt ->
  md_char_signed md = false /\
  to_ctype (cil_ikind_to_btype md CKChar vol) =
    Ctypes.Tint Ctypes.I8 Ctypes.Unsigned (to_attr vol).
Proof.
  intros md vol H.
  apply check_machdep_lp64_le_inv in H.
  destruct H as [_ [_ [Hcs _]]].
  split; [exact Hcs|].
  unfold cil_ikind_to_btype. rewrite Hcs. reflexivity.
Qed.

Theorem check_machdep_aarch64_ikind_signedness_agree : forall md k vol,
  check_machdep md aarch64_linux_compcert_cfg = VOk tt ->
  ctype_signed (to_ctype (cil_ikind_to_btype md k vol)) = Some (cil_ikind_signed md k).
Proof.
  intros md k vol H.
  apply check_machdep_lp64_le_inv in H.
  destruct H as [_ [_ [Hcs [_ [_ [_ [_ [Hsl _]]]]]]]].
  destruct k; simpl; try rewrite Hcs; try rewrite Hsl; reflexivity.
Qed.

Theorem check_machdep_riscv64_ikind_signedness_agree : forall md k vol,
  check_machdep md riscv64_linux_compcert_cfg = VOk tt ->
  ctype_signed (to_ctype (cil_ikind_to_btype md k vol)) = Some (cil_ikind_signed md k).
Proof.
  intros md k vol H.
  apply check_machdep_lp64_le_inv in H.
  destruct H as [_ [_ [Hcs [_ [_ [_ [_ [Hsl _]]]]]]]].
  destruct k; simpl; try rewrite Hcs; try rewrite Hsl; reflexivity.
Qed.

Theorem check_composite_env_sizeof_agree_aarch64 : forall md ce cce t,
  check_machdep md aarch64_linux_compcert_cfg = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_sizeof_type md ce t = Ctypes.sizeof cce (to_ctype t).
Proof.
  intros md ce cce t Hmd Hce Hcl.
  eapply check_composite_env_sizeof_agree_lp64; eassumption.
Qed.

Theorem check_composite_env_alignof_agree_aarch64 : forall md ce cce t,
  check_machdep md aarch64_linux_compcert_cfg = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_alignof_type md ce t = Ctypes.alignof cce (to_ctype t).
Proof.
  intros md ce cce t Hmd Hce Hcl.
  eapply check_composite_env_alignof_agree_lp64; eassumption.
Qed.

Theorem check_composite_env_sizeof_agree_riscv64 : forall md ce cce t,
  check_machdep md riscv64_linux_compcert_cfg = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_sizeof_type md ce t = Ctypes.sizeof cce (to_ctype t).
Proof.
  intros md ce cce t Hmd Hce Hcl.
  eapply check_composite_env_sizeof_agree_lp64; eassumption.
Qed.

Theorem check_composite_env_alignof_agree_riscv64 : forall md ce cce t,
  check_machdep md riscv64_linux_compcert_cfg = VOk tt ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_alignof_type md ce t = Ctypes.alignof cce (to_ctype t).
Proof.
  intros md ce cce t Hmd Hce Hcl.
  eapply check_composite_env_alignof_agree_lp64; eassumption.
Qed.

Theorem check_machdep_aarch64_rejects_signed_char :
  check_machdep x86_64_linux_cil_machdep aarch64_linux_compcert_cfg = VErr (MachdepMismatch 3).
Proof.
  reflexivity.
Qed.

Theorem check_machdep_riscv64_rejects_signed_char :
  check_machdep x86_64_linux_cil_machdep riscv64_linux_compcert_cfg = VErr (MachdepMismatch 3).
Proof.
  reflexivity.
Qed.

Theorem check_machdep_rejects_big_endian :
  let md_be := {|
    md_ptr_size := 8; md_big_endian := true; md_char_signed := false;
    md_sizeof_short := 2; md_sizeof_int := 4; md_sizeof_long := 8;
    md_sizeof_longlong := 8; md_sizeof_float := 4; md_sizeof_double := 8;
    md_alignof_short := 2; md_alignof_int := 4; md_alignof_long := 8;
    md_alignof_longlong := 8; md_alignof_float := 4; md_alignof_double := 8;
    md_alignof_ptr := 8 |} in
  check_machdep md_be aarch64_linux_compcert_cfg = VErr (MachdepMismatch 2) /\
  check_machdep md_be riscv64_linux_compcert_cfg = VErr (MachdepMismatch 2).
Proof.
  split; reflexivity.
Qed.

Lemma check_fields_pair_eq : forall fs1 fs2,
  check_fields_pair fs1 fs2 = VOk tt -> fs1 = fs2.
Proof.
  induction fs1 as [|f1 t1 IH]; destruct fs2 as [|f2 t2]; simpl; intro H;
    try reflexivity; try discriminate.
  destruct f1 as [id1 ty1 off1 bf1], f2 as [id2 ty2 off2 bf2]; simpl in *.
  destruct bf1; [discriminate|].
  destruct bf2; [discriminate|].
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct (Z.eqb off1 off2) eqn:Eoff; [|discriminate].
  destruct (btype_eqb ty1 ty2) eqn:Ety;
    [|destruct (btype_eqb (btype_strip_volatile ty1) (btype_strip_volatile ty2)); discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid].
  apply Z.eqb_eq in Eid. apply Z.eqb_eq in Eoff. apply btype_eqb_eq in Ety.
  subst. f_equal. apply IH. exact H.
Qed.

Lemma check_composite_pair_eq : forall c1 c2,
  check_composite_pair c1 c2 = VOk tt -> c1 = c2.
Proof.
  intros [id1 s1 pk1 sz1 al1 fs1] [id2 s2 pk2 sz2 al2 fs2] H.
  unfold check_composite_pair in H; simpl in *.
  destruct pk1; [discriminate|].
  destruct pk2; [discriminate|].
  destruct (Z.gtb id1 0 && Z.eqb id1 id2) eqn:Eid; [|discriminate].
  destruct (Bool.eqb s1 s2) eqn:Es; [|discriminate].
  destruct (Z.eqb sz1 sz2) eqn:Esz; [|discriminate].
  destruct (Z.eqb al1 al2) eqn:Eal; [|discriminate].
  apply andb_true_iff in Eid; destruct Eid as [_ Eid].
  apply Z.eqb_eq in Eid. apply Bool.eqb_prop in Es.
  apply Z.eqb_eq in Esz. apply Z.eqb_eq in Eal.
  apply check_fields_pair_eq in H.
  subst. reflexivity.
Qed.
