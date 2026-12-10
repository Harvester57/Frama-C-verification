From Stdlib Require Import ZArith Bool List Lia.
From KernelStdlibAuxVerified Require Import KsaBase.
Import ListNotations.

Open Scope Z_scope.

(** * KsaVariadic: Formal Verification of Frama-C Variadic AST Transformations

    Models and verifies the core algorithms of Frama-C's Variadic plugin
    (src/kernel/services/ast_transformations/variadic/), covering:
      1. KSA-VAR-01 (#410): format specifier parsing, scanf output direction
         (%[...], %Nc), buffer-range assigns synthesis, non-static char* and
         _Float64* argument inference.
      2. KSA-VAR-02 (#411): immutable static format-string resolution
         (const = true /\ volatile = false).
      3. KSA-VAR-03 (#412): printf %.*s / %.-Ns negative precision precondition
         soundness and scanf conditional \initialized postcondition soundness.
      4. KSA-VAR-04 (#413): wide format Buffer.get strict progress and
         termination, Buffer.getall error propagation on unterminated scansets,
         and non-crashing __int128 excess-arg formatting.
      5. KSA-VAR-05 (#414): va_start formal lookup finding __va_params
         before ghost formals instead of List.last.
      6. KSA-VAR-06 (#415): %zd/%zi/%zn signed ssize_t vs %tu/%to/%tx unsigned
         ptrdiff_t mapping and standard variadic function-pointer compatibility.
      7. Core variadic semantics: C99 default argument promotions,
         open/openat/fcntl/ioctl overload dispatch, and printf/snprintf frame
         soundness via KsaBase.frame_sound_mono.
*)

(** ** 1. Core Variadic Type System and Format AST *)

Inductive format_kind : Type := FPrintfLike | FScanfLike.

Inductive length_modifier : Type :=
| LMNone | LMhh | LMh | LMl | LMll | LMj | LMz | LMt | LML.

Inductive field_width : Type := FWNone | FWInt (n : Z) | FWStar.

Inductive precision_spec : Type := PNone | PInt (n : Z) | PStar.

Inductive scanf_conv : Type :=
| SC_d | SC_i | SC_u | SC_o | SC_x | SC_f | SC_f64
| SC_c | SC_s | SC_brackets (scanset : bstring) | SC_p | SC_n.

Inductive printf_conv : Type :=
| PC_d | PC_i | PC_u | PC_o | PC_x | PC_f | PC_f64 | PC_c | PC_s | PC_p | PC_n.

Record scanf_spec : Type := mk_scanf_spec {
  ss_suppress : bool;
  ss_width : option Z;
  ss_lm : length_modifier;
  ss_conv : scanf_conv;
}.

Record printf_spec : Type := mk_printf_spec {
  ps_width : field_width;
  ps_prec : precision_spec;
  ps_lm : length_modifier;
  ps_conv : printf_conv;
}.

Inductive arg_dir : Type :=
| ArgIn | ArgInArray (prec : option precision_spec) | ArgOut | ArgOutArray | ArgInOut.

Inductive c_signedness : Type := CSigned | CUnsigned.

Inductive var_ctype : Type :=
| VTInt : c_int_kind -> var_ctype
| VTFloat : c_float_kind -> var_ctype
| VTPtr : var_ctype -> var_ctype
| VTVoid.

Definition c_int_kind_eqb (k1 k2 : c_int_kind) : bool :=
  match k1, k2 with
  | CIKBool, CIKBool | CIKChar, CIKChar | CIKSChar, CIKSChar | CIKUChar, CIKUChar
  | CIKShort, CIKShort | CIKUShort, CIKUShort | CIKInt, CIKInt | CIKUInt, CIKUInt
  | CIKLong, CIKLong | CIKULong, CIKULong | CIKLongLong, CIKLongLong
  | CIKULongLong, CIKULongLong | CIKInt128, CIKInt128 | CIKUInt128, CIKUInt128 => true
  | _, _ => false
  end.

Lemma c_int_kind_eqb_iff : forall k1 k2, c_int_kind_eqb k1 k2 = true <-> k1 = k2.
Proof. intros [] []; simpl; split; intro H; try reflexivity; discriminate. Qed.

Definition c_float_kind_eqb (k1 k2 : c_float_kind) : bool :=
  match k1, k2 with
  | CFKFloat, CFKFloat | CFKDouble, CFKDouble | CFKLongDouble, CFKLongDouble => true
  | _, _ => false
  end.

Lemma c_float_kind_eqb_iff : forall k1 k2, c_float_kind_eqb k1 k2 = true <-> k1 = k2.
Proof. intros [] []; simpl; split; intro H; try reflexivity; discriminate. Qed.

Fixpoint var_ctype_eqb (t1 t2 : var_ctype) : bool :=
  match t1, t2 with
  | VTInt k1, VTInt k2 => c_int_kind_eqb k1 k2
  | VTFloat k1, VTFloat k2 => c_float_kind_eqb k1 k2
  | VTPtr p1, VTPtr p2 => var_ctype_eqb p1 p2
  | VTVoid, VTVoid => true
  | _, _ => false
  end.

Theorem var_ctype_eqb_iff : forall t1 t2,
  var_ctype_eqb t1 t2 = true <-> t1 = t2.
Proof.
  induction t1 as [k1 | fk1 | p1 IH |]; intros [k2 | fk2 | p2 |]; simpl;
    try (split; intro H; discriminate).
  - rewrite c_int_kind_eqb_iff. split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
  - rewrite c_float_kind_eqb_iff. split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
  - rewrite IH. split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
  - split; reflexivity.
Qed.

Definition var_ctype_size (t : var_ctype) : Z :=
  match t with
  | VTInt k => c_int_size k
  | VTFloat k => c_float_size k
  | VTPtr _ => 8
  | VTVoid => 0
  end.

Record var_fun_sig : Type := mk_var_fun_sig {
  vfs_fixed : list var_ctype;
  vfs_variadic : bool;
  vfs_ret : var_ctype;
}.

Fixpoint var_ctype_list_eqb (l1 l2 : list var_ctype) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => var_ctype_eqb x y && var_ctype_list_eqb xs ys
  | _, _ => false
  end.

Lemma var_ctype_list_eqb_iff : forall l1 l2,
  var_ctype_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| x xs IH]; intros [| y ys]; simpl;
    try (split; intro H; discriminate).
  - split; reflexivity.
  - rewrite andb_true_iff, var_ctype_eqb_iff, IH.
    split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Definition var_fun_sig_eqb (s1 s2 : var_fun_sig) : bool :=
  var_ctype_list_eqb (vfs_fixed s1) (vfs_fixed s2) &&
  Bool.eqb (vfs_variadic s1) (vfs_variadic s2) &&
  var_ctype_eqb (vfs_ret s1) (vfs_ret s2).

Theorem var_fun_sig_eqb_iff : forall s1 s2,
  var_fun_sig_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [f1 v1 r1] [f2 v2 r2]. unfold var_fun_sig_eqb. simpl.
  rewrite !andb_true_iff, var_ctype_list_eqb_iff, eqb_true_iff, var_ctype_eqb_iff.
  split; [intros [[-> ->] ->]; reflexivity | intro H; inversion H; repeat split; reflexivity].
Qed.

(** ** 2. KSA-VAR-01 (#410): scanf Output Direction, Buffer Assigns, and Non-Static Inference *)

(** Upstream format_typer.ml:127-129 classifies only `s as ArgOutArray;
    scansets %[...] and multi-char %Nc fall through to ArgOut (single element). *)
Definition scanf_arg_dir_upstream (s : scanf_spec) : arg_dir :=
  match ss_conv s with
  | SC_s => ArgOutArray
  | _ => ArgOut
  end.

(** Verified output direction: %s, %[...], and %Nc (with N > 1) write multiple
    elements and must receive ArgOutArray. *)
Definition scanf_arg_dir (s : scanf_spec) : arg_dir :=
  match ss_conv s with
  | SC_s | SC_brackets _ => ArgOutArray
  | SC_c =>
    match ss_width s with
    | Some w => if Z.gtb w 1 then ArgOutArray else ArgOut
    | None => ArgOut
    end
  | _ => ArgOut
  end.

Fixpoint type_scanf_format_upstream (specs : list scanf_spec) : list (scanf_spec * arg_dir) :=
  match specs with
  | [] => []
  | s :: rest =>
    if ss_suppress s then type_scanf_format_upstream rest
    else (s, scanf_arg_dir_upstream s) :: type_scanf_format_upstream rest
  end.

Fixpoint type_scanf_format (specs : list scanf_spec) : list (scanf_spec * arg_dir) :=
  match specs with
  | [] => []
  | s :: rest =>
    if ss_suppress s then type_scanf_format rest
    else (s, scanf_arg_dir s) :: type_scanf_format rest
  end.

(** Assigns zone synthesized from an argument direction (standard.ml:516-520). *)
Definition scanf_param_assigns (base : loc_id) (buf_len elem_sz : Z) (dir : arg_dir) : zone :=
  match dir with
  | ArgIn | ArgInArray _ => []
  | ArgOut | ArgInOut => [mk_byte_range base 0 elem_sz]
  | ArgOutArray => [mk_byte_range base 0 (buf_len * elem_sz)]
  end.

(** C99 7.19.6.2 maximum number of elements written by a scanf conversion into a
    buffer of capacity buf_len >= 1. *)
Definition scanf_max_write_elems (s : scanf_spec) (buf_len : Z) : Z :=
  match ss_conv s with
  | SC_s | SC_brackets _ =>
    match ss_width s with
    | Some w => Z.min buf_len (Z.max 1 (w + 1))
    | None => buf_len
    end
  | SC_c =>
    match ss_width s with
    | Some w => Z.min buf_len (Z.max 1 w)
    | None => Z.min buf_len 1
    end
  | _ => Z.min buf_len 1
  end.

Definition scanf_actual_write_zone (base : loc_id) (buf_len elem_sz : Z) (s : scanf_spec) : zone :=
  [mk_byte_range base 0 (scanf_max_write_elems s buf_len * elem_sz)].

Lemma single_range_zone_sub : forall base hi1 hi2,
  hi1 <= hi2 ->
  zone_sub [mk_byte_range base 0 hi1] [mk_byte_range base 0 hi2].
Proof.
  intros base hi1 hi2 Hle b off Hmem.
  simpl in Hmem |- *. rewrite orb_false_r in Hmem |- *.
  unfold in_byte_range in Hmem |- *. simpl in Hmem |- *.
  rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hmem |- *.
  lia.
Qed.

Theorem scanf_arg_dir_covers_c99_writes : forall s base buf_len elem_sz,
  1 <= buf_len ->
  1 <= elem_sz ->
  zone_sub (scanf_actual_write_zone base buf_len elem_sz s)
           (scanf_param_assigns base buf_len elem_sz (scanf_arg_dir s)).
Proof.
  intros s base buf_len elem_sz Hlen Hsz.
  unfold scanf_actual_write_zone, scanf_param_assigns, scanf_arg_dir,
         scanf_max_write_elems.
  destruct (ss_conv s); try (apply single_range_zone_sub; nia).
  - destruct (ss_width s) as [w |]; [| apply single_range_zone_sub; nia].
    destruct (Z.gtb w 1) eqn:Hgt.
    + apply Z.gtb_lt in Hgt. apply single_range_zone_sub. nia.
    + rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt.
      apply single_range_zone_sub. nia.
  - destruct (ss_width s) as [w |]; apply single_range_zone_sub; nia.
  - destruct (ss_width s) as [w |]; apply single_range_zone_sub; nia.
Qed.

Theorem type_scanf_format_sound : forall specs s dir base buf_len elem_sz,
  1 <= buf_len ->
  1 <= elem_sz ->
  In (s, dir) (type_scanf_format specs) ->
  ss_suppress s = false /\
  zone_sub (scanf_actual_write_zone base buf_len elem_sz s)
           (scanf_param_assigns base buf_len elem_sz dir).
Proof.
  induction specs as [| hd tl IH]; intros s dir base buf_len elem_sz Hlen Hsz Hin;
    simpl in Hin; [contradiction |].
  destruct (ss_suppress hd) eqn:Hsup; [exact (IH _ _ _ _ _ Hlen Hsz Hin) |].
  destruct Hin as [Heq | Hin]; [| exact (IH _ _ _ _ _ Hlen Hsz Hin)].
  inversion Heq; subst. split; [exact Hsup |].
  apply scanf_arg_dir_covers_c99_writes; assumption.
Qed.

Theorem scanf_arg_dir_frame_sound : forall s base buf_len elem_sz s1 s2,
  1 <= buf_len ->
  1 <= elem_sz ->
  frame_sound (scanf_actual_write_zone base buf_len elem_sz s) s1 s2 ->
  frame_sound (scanf_param_assigns base buf_len elem_sz (scanf_arg_dir s)) s1 s2.
Proof.
  intros s base buf_len elem_sz s1 s2 Hlen Hsz Hframe.
  eapply frame_sound_mono; [apply scanf_arg_dir_covers_c99_writes; assumption | exact Hframe].
Qed.

Theorem scanf_arg_dir_single_c_precise : forall suppress lm,
  scanf_arg_dir (mk_scanf_spec suppress None lm SC_c) = ArgOut /\
  scanf_arg_dir (mk_scanf_spec suppress (Some 1) lm SC_c) = ArgOut.
Proof. intros suppress lm. split; reflexivity. Qed.

Theorem scanf_arg_dir_non_vacuous :
  scanf_arg_dir (mk_scanf_spec false None LMNone (SC_brackets [97; 45; 122])) = ArgOutArray /\
  scanf_arg_dir (mk_scanf_spec false (Some 4) LMNone SC_c) = ArgOutArray /\
  scanf_arg_dir (mk_scanf_spec false None LMNone SC_c) = ArgOut.
Proof. repeat split; reflexivity. Qed.

Theorem scanf_arg_dir_upstream_unsound_brackets : forall base,
  let s := mk_scanf_spec false None LMNone (SC_brackets [97; 45; 122]) in
  zone_mem base 1 (scanf_actual_write_zone base 8 1 s) = true /\
  zone_mem base 1 (scanf_param_assigns base 8 1 (scanf_arg_dir_upstream s)) = false.
Proof.
  intro base. simpl. unfold in_byte_range. simpl. rewrite Z.eqb_refl. split; reflexivity.
Qed.

Theorem scanf_arg_dir_upstream_unsound_multichar : forall base,
  let s := mk_scanf_spec false (Some 4) LMNone SC_c in
  zone_mem base 1 (scanf_actual_write_zone base 8 1 s) = true /\
  zone_mem base 1 (scanf_param_assigns base 8 1 (scanf_arg_dir_upstream s)) = false.
Proof.
  intro base. simpl. unfold in_byte_range. simpl. rewrite Z.eqb_refl. split; reflexivity.
Qed.

(** Non-static scanf argument inference (standard.ml:631,647,711-727;
    format_typer.ml:84-86).
    Upstream maps char* -> ArgOut (single byte), _Float64* -> float* (4 bytes),
    and __int128* -> Kernel.fatal (KErrCrash). *)
Definition infer_scanf_spec_from_arg_upstream (arg_ty : var_ctype)
  : ksa_res (var_ctype * arg_dir) :=
  match arg_ty with
  | VTPtr pointed =>
    match pointed with
    | VTInt CIKChar | VTInt CIKSChar | VTInt CIKUChar =>
      KOk (VTPtr (VTInt CIKChar), ArgOut)
    | VTInt CIKInt128 | VTInt CIKUInt128 => KErr KErrCrash
    | VTFloat CFKDouble => KOk (VTPtr (VTFloat CFKFloat), ArgOut)
    | _ => KOk (VTPtr pointed, ArgOut)
    end
  | _ => KErr KErrTypeMismatch
  end.

Definition infer_scanf_spec_from_arg (arg_ty : var_ctype)
  : ksa_res (var_ctype * arg_dir) :=
  match arg_ty with
  | VTPtr pointed =>
    match pointed with
    | VTInt CIKChar | VTInt CIKSChar | VTInt CIKUChar =>
      KOk (VTPtr pointed, ArgOutArray)
    | VTInt CIKInt128 | VTInt CIKUInt128 => KErr KErrInvalidFormat
    | _ => KOk (VTPtr pointed, ArgOut)
    end
  | _ => KErr KErrTypeMismatch
  end.

Theorem infer_scanf_spec_preserves_pointee_type : forall pointed param_ty dir,
  infer_scanf_spec_from_arg (VTPtr pointed) = KOk (param_ty, dir) ->
  param_ty = VTPtr pointed.
Proof.
  intros [k | fk | p |] param_ty dir H; simpl in H;
    try (inversion H; reflexivity).
  destruct k; inversion H; reflexivity.
Qed.

Theorem infer_scanf_spec_char_ptr_array : forall k,
  (k = CIKChar \/ k = CIKSChar \/ k = CIKUChar) ->
  infer_scanf_spec_from_arg (VTPtr (VTInt k)) = KOk (VTPtr (VTInt k), ArgOutArray).
Proof. intros k [-> | [-> | ->]]; reflexivity. Qed.

Theorem infer_scanf_spec_f64_size_8 : forall param_ty dir,
  infer_scanf_spec_from_arg (VTPtr (VTFloat CFKDouble)) = KOk (param_ty, dir) ->
  param_ty = VTPtr (VTFloat CFKDouble) /\ var_ctype_size (VTFloat CFKDouble) = 8.
Proof. intros param_ty dir H. inversion H. split; reflexivity. Qed.

Theorem infer_scanf_spec_never_crashes : forall t,
  infer_scanf_spec_from_arg t <> KErr KErrCrash.
Proof.
  intros [k | fk | [k | fk | p |] |]; simpl; try discriminate.
  destruct k; discriminate.
Qed.

Theorem infer_scanf_spec_upstream_unsound_char_ptr :
  infer_scanf_spec_from_arg_upstream (VTPtr (VTInt CIKChar)) =
  KOk (VTPtr (VTInt CIKChar), ArgOut).
Proof. reflexivity. Qed.

Theorem infer_scanf_spec_upstream_unsound_f64 :
  infer_scanf_spec_from_arg_upstream (VTPtr (VTFloat CFKDouble)) =
  KOk (VTPtr (VTFloat CFKFloat), ArgOut) /\
  var_ctype_size (VTFloat CFKFloat) < var_ctype_size (VTFloat CFKDouble).
Proof. split; [reflexivity | simpl; lia]. Qed.

(** ** 3. KSA-VAR-02 (#411): Immutable Static Format-String Resolution *)

Record global_format_var : Type := mk_global_format_var {
  gfv_qual : c_qual;
  gfv_init : option bstring;
}.

Definition global_fmt_immutable (g : global_format_var) : Prop :=
  cq_const (gfv_qual g) = true /\ cq_volatile (gfv_qual g) = false.

(** Upstream standard.ml:388-396 ignores const and volatile qualifiers on global
    string initializers, pruning variadic arguments when the buffer is mutated. *)
Definition static_string_upstream (g : global_format_var) : option bstring :=
  gfv_init g.

(** Verified static_string resolves a global format initializer iff the element
    type is const-qualified and not volatile-qualified. *)
Definition static_string (g : global_format_var) : option bstring :=
  if cq_const (gfv_qual g) && negb (cq_volatile (gfv_qual g))
  then gfv_init g
  else None.

Definition static_string_sound (resolver : global_format_var -> option bstring) : Prop :=
  forall g s runtime_fmt,
    resolver g = Some s ->
    (global_fmt_immutable g -> gfv_init g = Some s -> runtime_fmt = s) ->
    runtime_fmt = s.

Theorem static_string_iff_immutable : forall g s,
  static_string g = Some s <->
  global_fmt_immutable g /\ gfv_init g = Some s.
Proof.
  intros [[c v] init] s. unfold static_string, global_fmt_immutable. simpl.
  destruct c, v; simpl.
  - split; [discriminate | intros [[_ Hv] _]; discriminate Hv].
  - split; [intro H; split; [split; reflexivity | exact H] | intros [[_ _] H]; exact H].
  - split; [discriminate | intros [[Hc _] _]; discriminate Hc].
  - split; [discriminate | intros [[Hc _] _]; discriminate Hc].
Qed.

Theorem static_string_sound_theorem :
  static_string_sound static_string.
Proof.
  intros g s runtime_fmt Hres Hc99.
  apply static_string_iff_immutable in Hres.
  destruct Hres as [Himm Hinit]. exact (Hc99 Himm Hinit).
Qed.

Theorem static_string_const_control : forall s,
  static_string (mk_global_format_var (mk_c_qual true false) (Some s)) = Some s.
Proof. intro s. reflexivity. Qed.

Theorem static_string_upstream_unsound_mutable :
  ~ static_string_sound static_string_upstream.
Proof.
  intro Hsound.
  set (g := mk_global_format_var (mk_c_qual false false) (Some [97; 98; 99; 100])).
  assert (Heq : [37; 100] = [97; 98; 99; 100]).
  { apply (Hsound g [97; 98; 99; 100] [37; 100]); [reflexivity |].
    intros [Hc _] _. discriminate Hc. }
  discriminate Heq.
Qed.

Theorem static_string_upstream_unsound_volatile :
  let g := mk_global_format_var (mk_c_qual true true) (Some [97; 98; 99; 100]) in
  static_string_upstream g = Some [97; 98; 99; 100] /\ static_string g = None.
Proof. split; reflexivity. Qed.

(** ** 4. KSA-VAR-03 (#412): Negative Precision Precondition & scanf \initialized Postcondition *)

Record c_str_buf : Type := mk_c_str_buf {
  csb_non_null : bool;
  csb_readable_len : Z;
  csb_nul_pos : option Z;
}.

Definition valid_read_string_b (b : c_str_buf) : bool :=
  csb_non_null b &&
  match csb_nul_pos b with
  | Some k => Z.leb 0 k && Z.ltb k (csb_readable_len b)
  | None => false
  end.

(** Faithful model of ACSL \valid_read(s+(0..n-1)) && \initialized(s+(0..n-1)):
    when n <= 0, 0..n-1 is empty, so the predicate holds vacuously even for NULL. *)
Definition valid_read_range_b (b : c_str_buf) (n : Z) : bool :=
  if Z.leb n 0 then true else csb_non_null b && Z.leb n (csb_readable_len b).

Definition valid_read_nstring_acsl (b : c_str_buf) (n : Z) : bool :=
  valid_read_range_b b n || valid_read_string_b b.

(** C99 7.19.6.1p5 ground truth for %s / %.*s / %.Ns:
    negative * precision is treated as omitted (requires valid_read_string). *)
Definition c99_printf_s_safe (b : c_str_buf) (prec : option Z) : bool :=
  match prec with
  | None => valid_read_string_b b
  | Some n =>
    if Z.ltb n 0 then valid_read_string_b b
    else if Z.eqb n 0 then true
    else valid_read_range_b b n || valid_read_string_b b
  end.

(** Upstream standard.ml:527-535 emits valid_read_nstring(v, n) unconditionally. *)
Definition printf_s_precond_upstream (b : c_str_buf) (prec : option Z) : bool :=
  match prec with
  | None => valid_read_string_b b
  | Some n => valid_read_nstring_acsl b n
  end.

Definition printf_s_precond (b : c_str_buf) (prec : option Z) : bool :=
  match prec with
  | None => valid_read_string_b b
  | Some n => if Z.ltb n 0 then valid_read_string_b b else valid_read_nstring_acsl b n
  end.

(** Upstream format_parser.ml:215 accepts '-' in literal precision (e.g. %.-1s). *)
Definition parse_precision_literal_upstream (n : Z) : ksa_res precision_spec :=
  KOk (PInt n).

Definition parse_precision_literal (n : Z) : ksa_res precision_spec :=
  if Z.ltb n 0 then KErr KErrInvalidFormat else KOk (PInt n).

Theorem printf_s_precond_sound : forall b prec,
  printf_s_precond b prec = c99_printf_s_safe b prec.
Proof.
  intros b [n |]; simpl; [| reflexivity].
  destruct (Z.ltb n 0) eqn:Hlt; [reflexivity |].
  apply Z.ltb_ge in Hlt. unfold valid_read_nstring_acsl, valid_read_range_b.
  destruct (Z.eqb n 0) eqn:Heq.
  - apply Z.eqb_eq in Heq. subst n. reflexivity.
  - apply Z.eqb_neq in Heq.
    assert (Hle : Z.leb n 0 = false) by (apply Z.leb_gt; lia).
    rewrite Hle. reflexivity.
Qed.

Theorem parse_precision_literal_nonneg : forall n p,
  parse_precision_literal n = KOk p -> 0 <= n.
Proof.
  intros n p H. unfold parse_precision_literal in H.
  destruct (Z.ltb n 0) eqn:Hlt; [discriminate | apply Z.ltb_ge; exact Hlt].
Qed.

Theorem printf_s_precond_non_vacuous :
  let ok_str := mk_c_str_buf true 6 (Some 5) in
  printf_s_precond ok_str (Some (-1)) = true /\
  printf_s_precond ok_str (Some 0) = true /\
  printf_s_precond ok_str (Some 3) = true.
Proof. repeat split; reflexivity. Qed.

Theorem printf_s_precond_upstream_unsound_null :
  let null_buf := mk_c_str_buf false 0 None in
  printf_s_precond_upstream null_buf (Some (-1)) = true /\
  c99_printf_s_safe null_buf (Some (-1)) = false.
Proof. split; reflexivity. Qed.

Theorem printf_s_precond_upstream_unsound_non_nul :
  let non_nul := mk_c_str_buf true 2 None in
  printf_s_precond_upstream non_nul (Some (-1)) = true /\
  c99_printf_s_safe non_nul (Some (-1)) = false.
Proof. split; reflexivity. Qed.

Theorem parse_precision_literal_upstream_unsound :
  parse_precision_literal_upstream (-1) = KOk (PInt (-1)) /\
  parse_precision_literal (-1) = KErr KErrInvalidFormat.
Proof. split; reflexivity. Qed.

(** scanf \initialized postcondition (standard.ml:537-539). *)
Record scanf_post_state : Type := mk_scanf_post_state {
  sps_ret : Z;
  sps_param_init : Z -> bool;
}.

Definition scanf_c99_post (n_assigns : Z) (st : scanf_post_state) : Prop :=
  -1 <= sps_ret st <= n_assigns /\
  forall idx, 0 <= idx < sps_ret st -> sps_param_init st idx = true.

Definition scanf_ensures_init_upstream (idx : Z) (st : scanf_post_state) : Prop :=
  sps_param_init st idx = true.

Definition scanf_ensures_init_upstream_b (is_init : bool) : bool := is_init.

Definition scanf_ensures_init (idx : Z) (st : scanf_post_state) : Prop :=
  idx < sps_ret st -> sps_param_init st idx = true.

Definition scanf_ensures_init_b (idx ret_val : Z) (is_init : bool) : bool :=
  negb (Z.ltb idx ret_val) || is_init.

Theorem scanf_ensures_init_b_iff : forall idx ret_val is_init,
  scanf_ensures_init_b idx ret_val is_init = true <->
  (idx < ret_val -> is_init = true).
Proof.
  intros idx ret_val is_init. unfold scanf_ensures_init_b.
  rewrite orb_true_iff, negb_true_iff, Z.ltb_ge. split.
  - intros [Hge | Hi] Hlt; [lia | exact Hi].
  - intro H. destruct (Z_lt_dec idx ret_val) as [Hlt | Hge];
      [right; exact (H Hlt) | left; lia].
Qed.

Theorem scanf_ensures_init_sound : forall n_assigns idx st,
  0 <= idx -> scanf_c99_post n_assigns st -> scanf_ensures_init idx st.
Proof. intros n_assigns idx st Hidx [_ Hinit] Hlt. apply Hinit. lia. Qed.

Theorem scanf_ensures_init_contract_sound : forall n_assigns idx,
  0 <= idx ->
  contract_sound_rel
    (fun (_ st' : scanf_post_state) (r : Z) =>
       r = sps_ret st' /\ scanf_c99_post n_assigns st')
    (mk_contract_spec (fun _ => True) (fun _ => [])
       (fun _ st' _ => scanf_ensures_init idx st') []).
Proof.
  intros n_assigns idx Hidx st st' r _ [_ Hc99].
  split; [eapply scanf_ensures_init_sound; eauto | constructor].
Qed.

Theorem scanf_ensures_init_upstream_unsound :
  exists st,
    scanf_c99_post 1 st /\
    ~ scanf_ensures_init_upstream 0 st /\
    scanf_ensures_init_upstream_b false = false /\
    scanf_ensures_init_b 0 0 false = true.
Proof.
  exists (mk_scanf_post_state 0 (fun _ => false)).
  unfold scanf_c99_post, scanf_ensures_init_upstream. simpl.
  repeat split; try lia; try reflexivity; discriminate.
Qed.

(** Symbolic ACSL formula plans for Variadic contract generation (#412). *)
Inductive var_acsl_plan : Type :=
| VPlanTrue
| VPlanValidReadString
| VPlanValidReadNStringConst (n : Z)
| VPlanValidReadNStringDyn
| VPlanPrecLtZero
| VPlanPrecGeZero
| VPlanResLe (k : Z)
| VPlanInitialized
| VPlanAnd (p1 p2 : var_acsl_plan)
| VPlanOr (p1 p2 : var_acsl_plan).

Definition printf_s_precond_plan (prec : precision_spec) : var_acsl_plan :=
  match prec with
  | PNone => VPlanValidReadString
  | PInt n =>
    if Z.ltb n 0 then VPlanValidReadString
    else VPlanValidReadNStringConst n
  | PStar =>
    VPlanAnd
      (VPlanOr VPlanPrecLtZero VPlanValidReadNStringDyn)
      (VPlanOr VPlanPrecGeZero VPlanValidReadString)
  end.

Fixpoint eval_printf_s_plan (b : c_str_buf) (dyn_prec : Z) (p : var_acsl_plan) : bool :=
  match p with
  | VPlanTrue => true
  | VPlanValidReadString => valid_read_string_b b
  | VPlanValidReadNStringConst n => valid_read_nstring_acsl b n
  | VPlanValidReadNStringDyn => valid_read_nstring_acsl b dyn_prec
  | VPlanPrecLtZero => Z.ltb dyn_prec 0
  | VPlanPrecGeZero => Z.leb 0 dyn_prec
  | VPlanAnd p1 p2 => eval_printf_s_plan b dyn_prec p1 && eval_printf_s_plan b dyn_prec p2
  | VPlanOr p1 p2 => eval_printf_s_plan b dyn_prec p1 || eval_printf_s_plan b dyn_prec p2
  | VPlanResLe _ | VPlanInitialized => false
  end.

Theorem printf_s_precond_plan_sound : forall b dyn_prec prec,
  eval_printf_s_plan b dyn_prec (printf_s_precond_plan prec) =
  printf_s_precond b
    (match prec with
     | PNone => None
     | PInt n => Some n
     | PStar => Some dyn_prec
     end).
Proof.
  intros b d [| n |]; simpl.
  - reflexivity.
  - destruct (Z.ltb n 0); reflexivity.
  - destruct (Z.ltb d 0) eqn:Hlt.
    + apply Z.ltb_lt in Hlt.
      assert (Hge : Z.leb 0 d = false) by (apply Z.leb_gt; lia).
      rewrite Hge. simpl. reflexivity.
    + apply Z.ltb_ge in Hlt.
      assert (Hge : Z.leb 0 d = true) by (apply Z.leb_le; lia).
      rewrite Hge. simpl. rewrite andb_true_r. reflexivity.
Qed.

(** Symbolic postcondition plan for scanf/non-scanf ArgOut parameters (#412):
    returns (optional ACSL postcondition plan, updated scanf output index).
    Per C99 7.19.6.2p12, %n does not increment the assignment count and is
    excluded from return-guarded \initialized. *)
Definition scanf_init_plan (is_scanf ret_is_void is_n : bool) (out_idx : Z)
  : option var_acsl_plan * Z :=
  if is_scanf && negb ret_is_void then
    if is_n then (None, out_idx)
    else (Some (VPlanOr (VPlanResLe out_idx) VPlanInitialized), out_idx + 1)
  else
    (Some VPlanInitialized, out_idx).

Fixpoint eval_scanf_init_plan (ret_val : Z) (is_init : bool) (p : var_acsl_plan) : bool :=
  match p with
  | VPlanTrue => true
  | VPlanResLe k => Z.leb ret_val k
  | VPlanInitialized => is_init
  | VPlanAnd p1 p2 => eval_scanf_init_plan ret_val is_init p1 && eval_scanf_init_plan ret_val is_init p2
  | VPlanOr p1 p2 => eval_scanf_init_plan ret_val is_init p1 || eval_scanf_init_plan ret_val is_init p2
  | _ => false
  end.

Theorem scanf_init_plan_sound : forall out_idx ret_val is_init,
  exists plan,
    scanf_init_plan true false false out_idx = (Some plan, out_idx + 1) /\
    eval_scanf_init_plan ret_val is_init plan = scanf_ensures_init_b out_idx ret_val is_init.
Proof.
  intros out_idx ret_val is_init.
  eexists. split; [reflexivity |].
  simpl. unfold scanf_ensures_init_b. f_equal.
  destruct (Z.ltb out_idx ret_val) eqn:Hlt.
  - apply Z.ltb_lt in Hlt. apply Z.leb_gt. lia.
  - apply Z.ltb_ge in Hlt. apply Z.leb_le. lia.
Qed.

Theorem scanf_init_plan_pct_n_omits : forall out_idx,
  scanf_init_plan true false true out_idx = (None, out_idx).
Proof. intro out_idx. reflexivity. Qed.

Theorem scanf_init_plan_non_scanf_unconditional : forall is_scanf ret_is_void is_n out_idx,
  (is_scanf = false \/ ret_is_void = true) ->
  scanf_init_plan is_scanf ret_is_void is_n out_idx = (Some VPlanInitialized, out_idx).
Proof.
  intros is_scanf ret_is_void is_n out_idx [H | H]; subst; unfold scanf_init_plan;
    [reflexivity | rewrite andb_false_r; reflexivity].
Qed.

(** ** 5. KSA-VAR-04 (#413): Wide Format Buffer Progress, getall/Format Parsing, and __int128 *)

Definition CHAR_NUL : Z := 0.
Definition CHAR_SUB : Z := 26.
Definition CHAR_LBRACKET : Z := 91.
Definition CHAR_RBRACKET : Z := 93.

(** Upstream format_parser.ml:134-137: omits incr i on NotAscii (> 255). *)
Definition buffer_get_upstream (ws : bstring) (i : nat) : Z * nat :=
  match nth_error ws i with
  | None => (CHAR_NUL, i)
  | Some c => if Z.leb 0 c && Z.leb c 255 then (c, S i) else (CHAR_SUB, i)
  end.

(** Verified Buffer.get: always advances i when in bounds. *)
Definition buffer_get (ws : bstring) (i : nat) : Z * nat :=
  match nth_error ws i with
  | None => (CHAR_NUL, i)
  | Some c => if Z.leb 0 c && Z.leb c 255 then (c, S i) else (CHAR_SUB, S i)
  end.

Fixpoint buffer_scan_fuel (step : bstring -> nat -> Z * nat)
  (fuel : nat) (ws : bstring) (i : nat) : option nat :=
  match fuel with
  | O => None
  | S fuel' =>
    let '(c, i') := step ws i in
    if Z.eqb c CHAR_NUL then Some i' else buffer_scan_fuel step fuel' ws i'
  end.

Theorem buffer_get_strict_progress : forall ws i c i',
  (i < length ws)%nat -> buffer_get ws i = (c, i') -> i' = S i.
Proof.
  intros ws i c i' Hlt Hget. unfold buffer_get in Hget.
  destruct (nth_error ws i) as [x |] eqn:Hnth.
  - destruct (Z.leb 0 x && Z.leb x 255); inversion Hget; reflexivity.
  - apply nth_error_None in Hnth. lia.
Qed.

Theorem buffer_get_oob_nul : forall ws i,
  (length ws <= i)%nat -> buffer_get ws i = (CHAR_NUL, i).
Proof.
  intros ws i Hge. unfold buffer_get.
  assert (Hnone : nth_error ws i = None) by (apply nth_error_None; lia).
  rewrite Hnone. reflexivity.
Qed.

Theorem buffer_get_terminates : forall fuel ws i,
  (i <= length ws)%nat ->
  (length ws - i < fuel)%nat ->
  exists final_i,
    buffer_scan_fuel buffer_get fuel ws i = Some final_i /\ (final_i <= length ws)%nat.
Proof.
  induction fuel as [| fuel' IH]; intros ws i Hle Hfuel; [lia |].
  simpl. destruct (le_lt_dec (length ws) i) as [Hge | Hlt].
  - rewrite (buffer_get_oob_nul ws i Hge). simpl. exists i. split; [reflexivity | exact Hle].
  - destruct (buffer_get ws i) as [c i'] eqn:Hget.
    pose proof (buffer_get_strict_progress ws i c i' Hlt Hget) as Hi'. subst i'.
    destruct (Z.eqb c CHAR_NUL); [exists (S i); split; [reflexivity | lia] | apply IH; lia].
Qed.

Theorem buffer_get_non_vacuous_wide :
  buffer_get [256] 0%nat = (CHAR_SUB, 1%nat) /\
  buffer_scan_fuel buffer_get 2 [256] 0%nat = Some 1%nat.
Proof. split; reflexivity. Qed.

Theorem buffer_get_upstream_stalls_non_ascii :
  buffer_get_upstream [256] 0%nat = (CHAR_SUB, 0%nat) /\
  forall fuel, buffer_scan_fuel buffer_get_upstream fuel [256] 0%nat = None.
Proof.
  split; [reflexivity |].
  induction fuel as [| fuel' IH]; simpl; [reflexivity | exact IH].
Qed.

(** Buffer.getall / scanset parsing (format_parser.ml:149-160, 232-242). *)
Fixpoint scan_brackets_upstream_aux (xs : bstring) (idx : nat) (acc : bstring)
  : ksa_res (bstring * nat) :=
  match xs with
  | [] => KOk (rev acc, idx) (* BUG: swallows Invalid_format on '\000' *)
  | c :: rest =>
    if Z.eqb c CHAR_NUL then KOk (rev acc, idx)
    else if Z.eqb c CHAR_RBRACKET then KOk (rev acc, S idx)
    else scan_brackets_upstream_aux rest (S idx) (c :: acc)
  end.

Definition parse_scanset_upstream (ws : bstring) (i : nat) : ksa_res (bstring * nat) :=
  scan_brackets_upstream_aux (skipn i ws) i [].

Fixpoint scan_brackets_aux (xs : bstring) (idx : nat) (acc : bstring)
  : ksa_res (bstring * nat) :=
  match xs with
  | [] => KErr KErrInvalidFormat
  | c :: rest =>
    if Z.eqb c CHAR_NUL then KErr KErrInvalidFormat
    else if Z.eqb c CHAR_RBRACKET then KOk (rev acc, S idx)
    else scan_brackets_aux rest (S idx) (c :: acc)
  end.

Definition parse_scanset (ws : bstring) (i : nat) : ksa_res (bstring * nat) :=
  scan_brackets_aux (skipn i ws) i [].

Lemma scan_brackets_aux_requires_rbracket : forall xs idx acc res_s next_i,
  scan_brackets_aux xs idx acc = KOk (res_s, next_i) -> In CHAR_RBRACKET xs.
Proof.
  induction xs as [| c rest IH]; intros idx acc res_s next_i H; simpl in H; [discriminate |].
  destruct (Z.eqb c CHAR_NUL); [discriminate |].
  destruct (Z.eqb c CHAR_RBRACKET) eqn:Hrb.
  - apply Z.eqb_eq in Hrb. left. exact Hrb.
  - right. eapply IH. exact H.
Qed.

Theorem parse_scanset_requires_closing_bracket : forall ws i acc next_i,
  parse_scanset ws i = KOk (acc, next_i) -> In CHAR_RBRACKET (skipn i ws).
Proof. intros ws i acc next_i H. eapply scan_brackets_aux_requires_rbracket. exact H. Qed.

Lemma scan_brackets_aux_no_rbracket_err : forall xs idx acc,
  ~ In CHAR_RBRACKET xs -> scan_brackets_aux xs idx acc = KErr KErrInvalidFormat.
Proof.
  induction xs as [| c rest IH]; intros idx acc Hnot; simpl; [reflexivity |].
  destruct (Z.eqb c CHAR_NUL); [reflexivity |].
  destruct (Z.eqb c CHAR_RBRACKET) eqn:Hrb.
  - apply Z.eqb_eq in Hrb. exfalso. apply Hnot. left. exact Hrb.
  - apply IH. intro Hin. apply Hnot. right. exact Hin.
Qed.

Theorem parse_scanset_unterminated_errors : forall ws i,
  ~ In CHAR_RBRACKET (skipn i ws) -> parse_scanset ws i = KErr KErrInvalidFormat.
Proof. intros ws i Hnot. apply scan_brackets_aux_no_rbracket_err. exact Hnot. Qed.

Theorem parse_scanset_valid_control :
  parse_scanset [97; 98; 99; 93] 0%nat = KOk ([97; 98; 99], 4%nat).
Proof. reflexivity. Qed.

Theorem parse_scanset_upstream_swallows_error :
  parse_scanset_upstream [97; 98; 99] 0%nat = KOk ([97; 98; 99], 3%nat) /\
  parse_scanset [97; 98; 99] 0%nat = KErr KErrInvalidFormat.
Proof. split; reflexivity. Qed.

(** Executable scanf specifier parser (expects slice after '%'). *)
Fixpoint parse_uint_aux (xs : bstring) (acc : Z) : Z * bstring :=
  match xs with
  | c :: rest =>
    if Z.leb 48 c && Z.leb c 57
    then parse_uint_aux rest (10 * acc + (c - 48))
    else (acc, xs)
  | [] => (acc, [])
  end.

Definition parse_opt_width (xs : bstring) : option Z * bstring :=
  match xs with
  | c :: rest =>
    if Z.leb 49 c && Z.leb c 57
    then let '(w, rem) := parse_uint_aux rest (c - 48) in (Some w, rem)
    else (None, xs)
  | [] => (None, [])
  end.

Definition parse_length_mod (xs : bstring) : length_modifier * bstring :=
  match xs with
  | 104 :: 104 :: rest => (LMhh, rest) (* "hh" *)
  | 104 :: rest => (LMh, rest)         (* "h" *)
  | 108 :: 108 :: rest => (LMll, rest) (* "ll" *)
  | 108 :: rest => (LMl, rest)         (* "l" *)
  | 106 :: rest => (LMj, rest)         (* "j" *)
  | 122 :: rest => (LMz, rest)         (* "z" *)
  | 116 :: rest => (LMt, rest)         (* "t" *)
  | 76 :: rest => (LML, rest)          (* "L" *)
  | _ => (LMNone, xs)
  end.

Definition parse_scanf_spec (xs : bstring) : ksa_res (scanf_spec * bstring) :=
  let '(sup, xs1) := match xs with 42 :: r => (true, r) | _ => (false, xs) end in
  let '(wid, xs2) := parse_opt_width xs1 in
  let '(lm, xs3) := parse_length_mod xs2 in
  match xs3 with
  | 100 :: r => KOk (mk_scanf_spec sup wid lm SC_d, r)
  | 105 :: r => KOk (mk_scanf_spec sup wid lm SC_i, r)
  | 117 :: r => KOk (mk_scanf_spec sup wid lm SC_u, r)
  | 111 :: r => KOk (mk_scanf_spec sup wid lm SC_o, r)
  | 120 :: r => KOk (mk_scanf_spec sup wid lm SC_x, r)
  | 88 :: r => KOk (mk_scanf_spec sup wid lm SC_x, r)
  | 102 :: r => KOk (mk_scanf_spec sup wid lm SC_f, r)
  | 99 :: r => KOk (mk_scanf_spec sup wid lm SC_c, r)
  | 115 :: r => KOk (mk_scanf_spec sup wid lm SC_s, r)
  | 112 :: r => KOk (mk_scanf_spec sup wid lm SC_p, r)
  | 110 :: r => KOk (mk_scanf_spec sup wid lm SC_n, r)
  | 91 :: r =>
    match scan_brackets_aux r 0%nat [] with
    | KOk (cs, consumed) => KOk (mk_scanf_spec sup wid lm (SC_brackets cs), skipn consumed r)
    | KErr e => KErr e
    end
  | _ => KErr KErrInvalidFormat
  end.

Lemma parse_uint_aux_ge : forall xs acc w rem,
  1 <= acc -> parse_uint_aux xs acc = (w, rem) -> 1 <= w.
Proof.
  induction xs as [| c rest IH]; intros acc w rem Hacc H; simpl in H.
  - inversion H; lia.
  - destruct (Z.leb 48 c && Z.leb c 57) eqn:Hd.
    + apply andb_true_iff in Hd. destruct Hd as [Hlo Hhi].
      apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
      apply (IH (10 * acc + (c - 48)) w rem); [lia | exact H].
    + inversion H; lia.
Qed.

Theorem parse_scanf_spec_width_pos : forall xs sp rem w,
  parse_scanf_spec xs = KOk (sp, rem) ->
  ss_width sp = Some w ->
  1 <= w.
Proof.
  intros xs sp rem w Hparse Hw.
  unfold parse_scanf_spec in Hparse.
  destruct (match xs with 42 :: r => (true, r) | _ => (false, xs) end) as [sup xs1].
  destruct (parse_opt_width xs1) as [wid xs2] eqn:Hopt.
  assert (Hwid_pos : forall w0, wid = Some w0 -> 1 <= w0).
  { intros w0 Heq. unfold parse_opt_width in Hopt.
    destruct xs1 as [| c rest]; [inversion Hopt; congruence |].
    destruct (Z.leb 49 c && Z.leb c 57) eqn:Hd; [| inversion Hopt; congruence].
    apply andb_true_iff in Hd. destruct Hd as [Hlo _]. apply Z.leb_le in Hlo.
    destruct (parse_uint_aux rest (c - 48)) as [w1 r1] eqn:Hu.
    inversion Hopt as [[Hw1 Hr1]].
    rewrite <- Hw1 in Heq. inversion Heq as [Hw0]. subst w1.
    apply (parse_uint_aux_ge rest (c - 48) w0 r1); [lia | exact Hu]. }
  assert (Hspec_wid : ss_width sp = wid).
  { destruct (parse_length_mod xs2) as [lm xs3].
    destruct xs3 as [| c r]; [discriminate |].
    destruct (Z.eq_dec c 91) as [-> | Hneq].
    - destruct (scan_brackets_aux r 0%nat []) as [[cs cons] | e];
        inversion Hparse; reflexivity.
    - destruct c as [| p | p]; try discriminate;
        repeat (destruct p; try (inversion Hparse; reflexivity); try discriminate; try congruence). }
  apply Hwid_pos. congruence.
Qed.

Theorem parse_scanf_spec_non_vacuous :
  parse_scanf_spec [52; 99] = KOk (mk_scanf_spec false (Some 4) LMNone SC_c, []) /\
  parse_scanf_spec [91; 97; 45; 122; 93] =
    KOk (mk_scanf_spec false None LMNone (SC_brackets [97; 45; 122]), []) /\
  parse_scanf_spec [122; 100] = KOk (mk_scanf_spec false None LMz SC_d, []) /\
  parse_scanf_spec [91; 97; 98; 99] = KErr KErrInvalidFormat.
Proof. repeat split; reflexivity. Qed.

(** __int128 formatting in standard.ml:642. *)
Definition format_of_ikind (k : c_int_kind) : ksa_res (length_modifier * printf_conv) :=
  match k with
  | CIKBool | CIKInt => KOk (LMNone, PC_d)
  | CIKChar => KOk (LMNone, PC_c)
  | CIKSChar => KOk (LMhh, PC_d)
  | CIKUChar => KOk (LMhh, PC_u)
  | CIKShort => KOk (LMh, PC_d)
  | CIKUShort => KOk (LMh, PC_u)
  | CIKUInt => KOk (LMNone, PC_u)
  | CIKLong => KOk (LMl, PC_d)
  | CIKULong => KOk (LMl, PC_u)
  | CIKLongLong => KOk (LMll, PC_d)
  | CIKULongLong => KOk (LMll, PC_u)
  | CIKInt128 | CIKUInt128 => KErr KErrInvalidFormat
  end.

Definition format_of_ikind_upstream (k : c_int_kind) : ksa_res (length_modifier * printf_conv) :=
  match k with
  | CIKInt128 | CIKUInt128 => KErr KErrCrash
  | _ => format_of_ikind k
  end.

Theorem format_of_ikind_never_crashes : forall k,
  format_of_ikind k <> KErr KErrCrash.
Proof. intros []; simpl; discriminate. Qed.

Theorem format_of_ikind_standard_ok : forall k,
  k <> CIKInt128 -> k <> CIKUInt128 -> ksa_is_ok (format_of_ikind k) = true.
Proof. intros [] H1 H2; simpl; try reflexivity; congruence. Qed.

Theorem format_of_ikind_upstream_crashes_int128 :
  format_of_ikind_upstream CIKInt128 = KErr KErrCrash /\
  format_of_ikind_upstream CIKUInt128 = KErr KErrCrash.
Proof. split; reflexivity. Qed.

(** ** 6. KSA-VAR-05 (#414): va_start Formal Lookup *)

Definition VPAR_ID : Z := 9999.
Definition VPAR_TYPE : var_ctype := VTPtr (VTPtr VTVoid).

Record va_formal : Type := mk_va_formal {
  vf_id : Z;
  vf_is_ghost : bool;
  vf_ty : var_ctype;
}.

Definition make_vpar : va_formal := mk_va_formal VPAR_ID false VPAR_TYPE.

Fixpoint has_vpar (fs : list va_formal) : bool :=
  match fs with
  | [] => false
  | f :: rest => Z.eqb (vf_id f) VPAR_ID || has_vpar rest
  end.

Fixpoint filter_non_ghost (fs : list va_formal) : list va_formal :=
  match fs with
  | [] => []
  | f :: rest => if vf_is_ghost f then filter_non_ghost rest else f :: filter_non_ghost rest
  end.

Fixpoint filter_ghost (fs : list va_formal) : list va_formal :=
  match fs with
  | [] => []
  | f :: rest => if vf_is_ghost f then f :: filter_ghost rest else filter_ghost rest
  end.

(** Exact model of generic.ml:42-52 add_vpar: inserts __va_params before ghost formals. *)
Definition add_vpar (fs : list va_formal) : list va_formal :=
  if has_vpar fs then fs
  else filter_non_ghost fs ++ [make_vpar] ++ filter_ghost fs.

Fixpoint list_last_opt {A : Type} (xs : list A) : option A :=
  match xs with
  | [] => None
  | [x] => Some x
  | _ :: rest => list_last_opt rest
  end.

(** Upstream generic.ml:63-73: blindly picks List.last (getFormalsDecl caller). *)
Definition va_start_find_vpar_upstream (fs : list va_formal) : ksa_res va_formal :=
  match list_last_opt fs with
  | Some f => KOk f
  | None => KErr KErrMissingVar
  end.

(** Verified va_start lookup: finds the non-ghost __va_params formal. *)
Fixpoint va_start_find_vpar (fs : list va_formal) : ksa_res va_formal :=
  match fs with
  | [] => KErr KErrMissingVar
  | f :: rest =>
    if negb (vf_is_ghost f) && Z.eqb (vf_id f) VPAR_ID then KOk f
    else va_start_find_vpar rest
  end.

Lemma va_start_find_vpar_app_none : forall xs ys,
  has_vpar xs = false -> va_start_find_vpar (xs ++ ys) = va_start_find_vpar ys.
Proof.
  induction xs as [| f rest IH]; intros ys Hno; simpl in *; [reflexivity |].
  apply orb_false_iff in Hno. destruct Hno as [Hneq Hrest].
  rewrite Hneq, andb_false_r. apply IH. exact Hrest.
Qed.

Lemma filter_non_ghost_has_vpar_false : forall fs,
  has_vpar fs = false -> has_vpar (filter_non_ghost fs) = false.
Proof.
  induction fs as [| f rest IH]; intro Hno; simpl in *; [reflexivity |].
  apply orb_false_iff in Hno. destruct Hno as [Hneq Hrest].
  destruct (vf_is_ghost f); [apply IH; exact Hrest | simpl; rewrite Hneq; apply IH; exact Hrest].
Qed.

Theorem va_start_find_vpar_after_add_vpar : forall fs,
  has_vpar fs = false -> va_start_find_vpar (add_vpar fs) = KOk make_vpar.
Proof.
  intros fs Hno. unfold add_vpar. rewrite Hno.
  rewrite va_start_find_vpar_app_none; [reflexivity |].
  apply filter_non_ghost_has_vpar_false. exact Hno.
Qed.

Theorem va_start_find_vpar_type_sound : forall fs f,
  has_vpar fs = false ->
  va_start_find_vpar (add_vpar fs) = KOk f ->
  vf_id f = VPAR_ID /\ vf_is_ghost f = false /\ vf_ty f = VPAR_TYPE.
Proof.
  intros fs f Hno Hfind.
  rewrite (va_start_find_vpar_after_add_vpar fs Hno) in Hfind.
  inversion Hfind. repeat split; reflexivity.
Qed.

Theorem va_start_find_vpar_rejects_non_variadic : forall fs,
  has_vpar fs = false -> va_start_find_vpar fs = KErr KErrMissingVar.
Proof.
  induction fs as [| f rest IH]; intro Hno; simpl in *; [reflexivity |].
  apply orb_false_iff in Hno. destruct Hno as [Hneq Hrest].
  rewrite Hneq, andb_false_r. apply IH. exact Hrest.
Qed.

Theorem va_start_find_vpar_upstream_unsound_ghost :
  let n_formal := mk_va_formal 1 false (VTInt CIKInt) in
  let g_formal := mk_va_formal 2 true VPAR_TYPE in
  va_start_find_vpar_upstream (add_vpar [n_formal; g_formal]) = KOk g_formal /\
  va_start_find_vpar (add_vpar [n_formal; g_formal]) = KOk make_vpar.
Proof. split; reflexivity. Qed.

Theorem va_start_find_vpar_upstream_unsound_non_variadic :
  let x_formal := mk_va_formal 1 false (VTInt CIKInt) in
  va_start_find_vpar_upstream [x_formal] = KOk x_formal /\
  va_start_find_vpar [x_formal] = KErr KErrMissingVar.
Proof. split; reflexivity. Qed.

(** ** 7. KSA-VAR-06 (#415): %zd/%tu Signedness & Standard Variadic Function Pointers *)

Definition int_conv_signedness (c : scanf_conv) : option c_signedness :=
  match c with
  | SC_d | SC_i | SC_n => Some CSigned
  | SC_u | SC_o | SC_x => Some CUnsigned
  | _ => None
  end.

(** Verified C99 7.19.6.1p7 / 7.19.6.2p11 length-modifier typing:
    %zd/%zi/%zn -> signed ssize_t (CIKLong); %tu/%to/%tx -> unsigned ptrdiff_t (CIKULong). *)
Definition type_int_lm (lm : length_modifier) (c : scanf_conv) : option c_int_kind :=
  match int_conv_signedness c with
  | None => None
  | Some CSigned =>
    match lm with
    | LMNone => Some CIKInt | LMhh => Some CIKSChar | LMh => Some CIKShort
    | LMl | LMz | LMt => Some CIKLong | LMll | LMj => Some CIKLongLong | LML => None
    end
  | Some CUnsigned =>
    match lm with
    | LMNone => Some CIKUInt | LMhh => Some CIKUChar | LMh => Some CIKUShort
    | LMl | LMz | LMt => Some CIKULong | LMll | LMj => Some CIKULongLong | LML => None
    end
  end.

(** Upstream format_typer.ml:38,47,62,74,83,96 maps %zd/%zi/%zn to unsigned size_t
    (CIKULong) and %tu/%to/%tx to signed ptrdiff_t (CIKLong). *)
Definition type_int_lm_upstream (lm : length_modifier) (c : scanf_conv) : option c_int_kind :=
  match lm, int_conv_signedness c with
  | LMz, Some CSigned => Some CIKULong
  | LMt, Some CUnsigned => Some CIKLong
  | _, _ => type_int_lm lm c
  end.

Theorem type_int_lm_preserves_signedness : forall lm c k sgn,
  int_conv_signedness c = Some sgn ->
  type_int_lm lm c = Some k ->
  c_int_signed k = match sgn with CSigned => true | CUnsigned => false end.
Proof.
  intros lm c k sgn Hsgn Hty. unfold type_int_lm in Hty. rewrite Hsgn in Hty.
  destruct sgn, lm; inversion Hty; reflexivity.
Qed.

Theorem type_int_lm_size_64_for_z_t : forall lm c k,
  (lm = LMz \/ lm = LMt) -> type_int_lm lm c = Some k -> c_int_size k = 8.
Proof.
  intros lm c k [-> | ->] Hty; unfold type_int_lm in Hty;
    destruct (int_conv_signedness c) as [[|] |]; inversion Hty; reflexivity.
Qed.

Theorem type_int_lm_non_vacuous :
  type_int_lm LMz SC_d = Some CIKLong /\ type_int_lm LMz SC_n = Some CIKLong /\
  type_int_lm LMz SC_u = Some CIKULong /\ type_int_lm LMt SC_d = Some CIKLong /\
  type_int_lm LMt SC_u = Some CIKULong /\ type_int_lm LMt SC_x = Some CIKULong.
Proof. repeat split; reflexivity. Qed.

Theorem type_int_lm_upstream_unsound_zd :
  type_int_lm_upstream LMz SC_d = Some CIKULong /\
  type_int_lm_upstream LMz SC_i = Some CIKULong /\
  type_int_lm_upstream LMz SC_n = Some CIKULong /\
  c_int_signed CIKULong = false.
Proof. repeat split; reflexivity. Qed.

Theorem type_int_lm_upstream_unsound_tu :
  type_int_lm_upstream LMt SC_u = Some CIKLong /\
  type_int_lm_upstream LMt SC_o = Some CIKLong /\
  type_int_lm_upstream LMt SC_x = Some CIKLong /\
  c_int_signed CIKLong = true.
Proof. repeat split; reflexivity. Qed.

(** Standard variadic function-pointer compatibility (translate.ml:97-98,115-116). *)
Inductive vf_class : Type := VFGeneric | VFBuiltin | VFFormatFun | VFOverload | VFMisc.

Definition translate_fun_sig (sig : var_fun_sig) : var_fun_sig :=
  if vfs_variadic sig
  then mk_var_fun_sig (vfs_fixed sig ++ [VPAR_TYPE]) false (vfs_ret sig)
  else sig.

(** Upstream translate.ml:97-98,115-116,273-280 translates fp via vtype while
    skipping GFunDecl for VFFormatFun/VFOverload/VFMisc. *)
Definition funptr_compat_upstream (cls : vf_class) (fixed : list var_ctype) (ret : var_ctype)
  : ksa_res (var_fun_sig * var_fun_sig) :=
  let orig := mk_var_fun_sig fixed true ret in
  let fp_sig := translate_fun_sig orig in
  match cls with
  | VFBuiltin => KErr KErrTypeMismatch
  | VFGeneric => KOk (fp_sig, translate_fun_sig orig)
  | VFFormatFun | VFOverload | VFMisc => KOk (fp_sig, orig)
  end.

Definition funptr_compat (cls : vf_class) (fixed : list var_ctype) (ret : var_ctype)
  : ksa_res (var_fun_sig * var_fun_sig) :=
  let tr := translate_fun_sig (mk_var_fun_sig fixed true ret) in
  match cls with
  | VFGeneric => KOk (tr, tr)
  | VFBuiltin | VFFormatFun | VFOverload | VFMisc => KErr KErrTypeMismatch
  end.

Theorem funptr_compat_type_equal : forall cls fixed ret fp_sig decl_sig,
  funptr_compat cls fixed ret = KOk (fp_sig, decl_sig) -> fp_sig = decl_sig.
Proof.
  intros [] fixed ret fp_sig decl_sig H; simpl in H; try discriminate.
  inversion H. reflexivity.
Qed.

Theorem funptr_compat_generic_ok : forall fixed ret,
  let tr := translate_fun_sig (mk_var_fun_sig fixed true ret) in
  funptr_compat VFGeneric fixed ret = KOk (tr, tr).
Proof. intros fixed ret. reflexivity. Qed.

Theorem funptr_compat_upstream_mismatch_format : forall fixed ret,
  exists fp_sig decl_sig,
    funptr_compat_upstream VFFormatFun fixed ret = KOk (fp_sig, decl_sig) /\
    fp_sig <> decl_sig.
Proof.
  intros fixed ret. eexists. eexists. split; [reflexivity |].
  intro Heq. inversion Heq.
Qed.

(** ** 8. General Core Variadic Semantics *)

(** *** 8.1 C99 Default Argument Promotions (ISO C99 6.5.2.2p6) *)

Definition default_arg_promote (t : var_ctype) : var_ctype :=
  match t with
  | VTInt k => VTInt (c_int_promote k)
  | VTFloat CFKFloat => VTFloat CFKDouble
  | _ => t
  end.

Theorem default_arg_promote_idempotent : forall t,
  default_arg_promote (default_arg_promote t) = default_arg_promote t.
Proof.
  intros [k | fk | p |]; simpl; try reflexivity.
  - destruct k; reflexivity.
  - destruct fk; reflexivity.
Qed.

Theorem default_arg_promote_int_size_ge_4 : forall k,
  4 <= var_ctype_size (default_arg_promote (VTInt k)).
Proof. intro k. simpl. apply c_int_promote_size_ge_4. Qed.

Theorem default_arg_promote_float_size_ge_8 : forall fk,
  8 <= var_ctype_size (default_arg_promote (VTFloat fk)).
Proof. intros []; simpl; lia. Qed.

Theorem default_arg_promote_no_narrow_float : forall t,
  default_arg_promote t <> VTFloat CFKFloat.
Proof. intros [k | [] | p |]; simpl; discriminate. Qed.

(** *** 8.2 POSIX Variadic Overload Dispatch (open / openat / fcntl / ioctl) *)

Inductive overload_fun : Type := OvfOpen | OvfOpenAt | OvfFcntl | OvfIoctl.

Inductive overload_variant : Type :=
| OvOpen2 | OvOpen3 | OvOpenAt3 | OvOpenAt4
| OvFcntl2 | OvFcntl3Int | OvFcntl3Ptr | OvIoctl2 | OvIoctl3Int | OvIoctl3Ptr.

Definition is_char_ptr (t : var_ctype) : bool :=
  match t with VTPtr (VTInt CIKChar) => true | _ => false end.

Definition is_int_type (t : var_ctype) : bool :=
  match t with VTInt _ => true | _ => false end.

Definition is_ptr_type (t : var_ctype) : bool :=
  match t with VTPtr _ => true | _ => false end.

Definition dispatch_overload (fn : overload_fun) (args : list var_ctype)
  : ksa_res overload_variant :=
  match fn, args with
  | OvfOpen, [t0; t1] =>
    if is_char_ptr t0 && is_int_type t1 then KOk OvOpen2 else KErr KErrTypeMismatch
  | OvfOpen, [t0; t1; t2] =>
    if is_char_ptr t0 && is_int_type t1 && is_int_type t2 then KOk OvOpen3
    else KErr KErrTypeMismatch
  | OvfOpenAt, [t0; t1; t2] =>
    if is_int_type t0 && is_char_ptr t1 && is_int_type t2 then KOk OvOpenAt3
    else KErr KErrTypeMismatch
  | OvfOpenAt, [t0; t1; t2; t3] =>
    if is_int_type t0 && is_char_ptr t1 && is_int_type t2 && is_int_type t3
    then KOk OvOpenAt4 else KErr KErrTypeMismatch
  | OvfFcntl, [t0; t1] =>
    if is_int_type t0 && is_int_type t1 then KOk OvFcntl2 else KErr KErrTypeMismatch
  | OvfFcntl, [t0; t1; t2] =>
    if is_int_type t0 && is_int_type t1 then
      if is_int_type t2 then KOk OvFcntl3Int
      else if is_ptr_type t2 then KOk OvFcntl3Ptr else KErr KErrTypeMismatch
    else KErr KErrTypeMismatch
  | OvfIoctl, [t0; t1] =>
    if is_int_type t0 && is_int_type t1 then KOk OvIoctl2 else KErr KErrTypeMismatch
  | OvfIoctl, [t0; t1; t2] =>
    if is_int_type t0 && is_int_type t1 then
      if is_int_type t2 then KOk OvIoctl3Int
      else if is_ptr_type t2 then KOk OvIoctl3Ptr else KErr KErrTypeMismatch
    else KErr KErrTypeMismatch
  | _, _ => KErr KErrTypeMismatch
  end.

Definition overload_expected_arity (v : overload_variant) : nat :=
  match v with
  | OvOpen2 | OvFcntl2 | OvIoctl2 => 2%nat
  | OvOpen3 | OvOpenAt3 | OvFcntl3Int | OvFcntl3Ptr | OvIoctl3Int | OvIoctl3Ptr => 3%nat
  | OvOpenAt4 => 4%nat
  end.

Theorem dispatch_overload_arity_sound : forall fn args v,
  dispatch_overload fn args = KOk v -> length args = overload_expected_arity v.
Proof.
  intros fn args v H.
  destruct fn; destruct args as [| t0 [| t1 [| t2 [| t3 [| t4 rest]]]]];
    simpl in H; try discriminate.
  - destruct (is_char_ptr t0 && is_int_type t1); inversion H; reflexivity.
  - destruct (is_char_ptr t0 && is_int_type t1 && is_int_type t2); inversion H; reflexivity.
  - destruct (is_int_type t0 && is_char_ptr t1 && is_int_type t2); inversion H; reflexivity.
  - destruct (is_int_type t0 && is_char_ptr t1 && is_int_type t2 && is_int_type t3);
      inversion H; reflexivity.
  - destruct (is_int_type t0 && is_int_type t1); inversion H; reflexivity.
  - destruct (is_int_type t0 && is_int_type t1); [| discriminate].
    destruct (is_int_type t2); [inversion H; reflexivity |].
    destruct (is_ptr_type t2); [inversion H; reflexivity | discriminate].
  - destruct (is_int_type t0 && is_int_type t1); inversion H; reflexivity.
  - destruct (is_int_type t0 && is_int_type t1); [| discriminate].
    destruct (is_int_type t2); [inversion H; reflexivity |].
    destruct (is_ptr_type t2); [inversion H; reflexivity | discriminate].
Qed.

Theorem dispatch_overload_non_vacuous :
  let cstr := VTPtr (VTInt CIKChar) in
  let cint := VTInt CIKInt in
  let cuint := VTInt CIKUInt in
  let culong := VTInt CIKULong in
  let vptr := VTPtr VTVoid in
  dispatch_overload OvfOpen [cstr; cint] = KOk OvOpen2 /\
  dispatch_overload OvfOpen [cstr; cint; cuint] = KOk OvOpen3 /\
  dispatch_overload OvfFcntl [cint; cint] = KOk OvFcntl2 /\
  dispatch_overload OvfFcntl [cint; cint; cint] = KOk OvFcntl3Int /\
  dispatch_overload OvfFcntl [cint; cint; vptr] = KOk OvFcntl3Ptr /\
  dispatch_overload OvfIoctl [cint; culong] = KOk OvIoctl2 /\
  dispatch_overload OvfIoctl [cint; culong; vptr] = KOk OvIoctl3Ptr /\
  dispatch_overload OvfOpen [cstr] = KErr KErrTypeMismatch.
Proof. repeat split; reflexivity. Qed.

(** *** 8.3 printf / snprintf Frame Soundness via KsaBase.frame_sound_mono *)

Fixpoint n_locs_zone (n_locs : list (loc_id * Z)) : zone :=
  match n_locs with
  | [] => []
  | (b, sz) :: rest => mk_byte_range b 0 sz :: n_locs_zone rest
  end.

Definition printf_assigns_zone (out_loc : loc_id) (out_cap : Z)
  (n_locs : list (loc_id * Z)) : zone :=
  mk_byte_range out_loc 0 out_cap :: n_locs_zone n_locs.

Definition snprintf_assigns_zone (buf : loc_id) (buf_cap : Z)
  (n_locs : list (loc_id * Z)) : zone :=
  if Z.leb buf_cap 0 then n_locs_zone n_locs
  else mk_byte_range buf 0 buf_cap :: n_locs_zone n_locs.

Lemma range_prefix_zone_sub : forall b w cap rest,
  0 <= w <= cap ->
  zone_sub (mk_byte_range b 0 w :: rest) (mk_byte_range b 0 cap :: rest).
Proof.
  intros b w cap rest Hw x off Hmem. simpl in Hmem |- *.
  apply orb_true_iff in Hmem. apply orb_true_iff.
  destruct Hmem as [Hhead | Htail]; [left | right; exact Htail].
  unfold in_byte_range in Hhead |- *. simpl in Hhead |- *.
  rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in Hhead |- *. lia.
Qed.

Theorem printf_frame_sound : forall out_cap out_written n_locs s1 s2,
  0 <= out_written <= out_cap ->
  frame_sound (mk_byte_range LOC_STDOUT 0 out_written :: n_locs_zone n_locs) s1 s2 ->
  frame_sound (printf_assigns_zone LOC_STDOUT out_cap n_locs) s1 s2.
Proof.
  intros out_cap out_written n_locs s1 s2 Hw Hframe.
  unfold printf_assigns_zone.
  eapply frame_sound_mono; [apply range_prefix_zone_sub; exact Hw | exact Hframe].
Qed.

Theorem snprintf_frame_sound : forall buf buf_cap written n_locs s1 s2,
  0 < buf_cap ->
  0 <= written <= buf_cap ->
  frame_sound (mk_byte_range buf 0 written :: n_locs_zone n_locs) s1 s2 ->
  frame_sound (snprintf_assigns_zone buf buf_cap n_locs) s1 s2.
Proof.
  intros buf buf_cap written n_locs s1 s2 Hpos Hw Hframe.
  unfold snprintf_assigns_zone.
  assert (Hle : Z.leb buf_cap 0 = false) by (apply Z.leb_gt; lia).
  rewrite Hle.
  eapply frame_sound_mono; [apply range_prefix_zone_sub; exact Hw | exact Hframe].
Qed.

Theorem snprintf_zero_cap_frame_sound : forall buf n_locs s1 s2,
  frame_sound (n_locs_zone n_locs) s1 s2 ->
  frame_sound (snprintf_assigns_zone buf 0 n_locs) s1 s2.
Proof. intros buf n_locs s1 s2 Hframe. unfold snprintf_assigns_zone. simpl. exact Hframe. Qed.
