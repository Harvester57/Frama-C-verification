(* AcslCoerce.v -- Stage 40 (AcslTyping_core).

   Numeric coercion of C-typed constants to the ACSL arithmetic types
   [integer] and [real]: Logic_utils.numeric_coerce
   (src/kernel/services/ast_queries/logic_utils.ml:318-350), called by
   Logic_typing.logic_coerce / mk_cast_conf when a C-typed term meets an
   [integer] / [real] context, and by Logic_utils.expr_to_term when RTE,
   WP and E-ACSL build annotations from C code.

   A real constant is the record Cil_types.logic_real: its literal text
   (here: its exact value [lit] and whether it carries an f/d suffix),
   and the three floats [r_lower], [r_nearest], [r_upper].  ACSL (and
   WP, Cfloat.parse_literal) give an unsuffixed literal its exact
   decimal value; a suffixed one denotes the float it rounds to.  A C
   literal [0.1] is turned into such a record by constant_to_lconstant
   (lines 259-262) with r_literal = "0.1" and the three bounds equal to
   the double nearest to 1/10, computed here by CompCert's
   [Float.from_parsed] (C99 6.4.4.2, round to nearest).

   Value preservation of the coercion is the specification:
   [denote (coerce t) == denote t].  The upstream guards
   [Cil.isExactFloat fk r] (r_lower = r_upper, finite) and
   [Cil.fitsInInt ik v] (8 bits for _Bool) do not imply it; they are
   refuted in NegativeWitnesses.v (issues #236 and #240).  The corrected
   guards are proved to preserve values. *)

From Stdlib Require Import ZArith QArith Lia List Bool.
From Flocq Require Import IEEE754.Binary.
From compcert.lib Require Import Floats.
From AcslTypingVerified Require Import AcslTypes.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Exact rational value of a finite binary float.                     *)
(* ------------------------------------------------------------------ *)

Definition q_of_mant_exp (s : bool) (m : positive) (e : Z) : Q :=
  let n := if s then Z.neg m else Z.pos m in
  match e with
  | Z0 => inject_Z n
  | Zpos p => inject_Z (n * 2 ^ Zpos p)
  | Zneg p => Qmake n (Pos.pow 2 p)
  end.

Definition q_of_binary {prec emax : Z} (f : binary_float prec emax) : option Q :=
  match f with
  | B754_zero _ _ _ => Some 0%Q
  | B754_finite _ _ s m e _ => Some (q_of_mant_exp s m e)
  | _ => None
  end.

Definition q_of_double (f : float) : option Q := q_of_binary f.
Definition q_of_single (f : float32) : option Q := q_of_binary f.

(* ------------------------------------------------------------------ *)
(* Logic reals (Cil_types.logic_real).                                 *)
(* ------------------------------------------------------------------ *)

Record lreal : Type := mk_lreal {
  r_lit : Q;              (* exact value of the literal text *)
  r_suffixed : bool;      (* literal ends with f, d, F32 or F64 *)
  r_lower : Q;
  r_nearest : Q;
  r_upper : Q;
  r_finite : bool         (* the three bounds are finite floats *)
}.

(* Value of a real literal of type [real] (Cfloat.parse_literal): the
   exact decimal value, or the float it denotes when suffixed. *)
Definition lit_denote (r : lreal) : Q :=
  if r_suffixed r then r_nearest r else r_lit r.

(* Rounding of a decimal literal m * 10^e of the given C float kind
   (long double is a double on the default machdep). *)
Definition round_literal (fk : fkind) (m : positive) (e : Z) : option Q :=
  match fk with
  | FFloat => q_of_single (Float32.from_parsed 10 m e)
  | FDouble | FLongDouble => q_of_double (Float.from_parsed 10 m e)
  end.

Definition dec_value (m : positive) (e : Z) : Q :=
  match e with
  | Z0 => inject_Z (Zpos m)
  | Zpos p => inject_Z (Zpos m * 10 ^ Zpos p)
  | Zneg p => Qmake (Zpos m) (Pos.pow 10 p)
  end.

(* constant_to_lconstant (CReal (f, fk, Some s)) = LReal (real_of_float s f)
   for a C literal m.e (unsuffixed text, e.g. "0.1"). *)
Definition c_literal (fk : fkind) (m : positive) (e : Z) : lreal :=
  match round_literal fk m e with
  | Some v => mk_lreal (dec_value m e) false v v v true
  | None => mk_lreal (dec_value m e) false 0 0 0 false
  end.

(* parse_float for an ACSL literal with an exact suffix ("0.1f"). *)
Definition acsl_suffixed_literal (fk : fkind) (m : positive) (e : Z) : lreal :=
  match round_literal fk m e with
  | Some v => mk_lreal (dec_value m e) true v v v true
  | None => mk_lreal (dec_value m e) true 0 0 0 false
  end.

(* ------------------------------------------------------------------ *)
(* Coerced terms.                                                      *)
(* ------------------------------------------------------------------ *)

Inductive cterm : Type :=
  | CTInt (v : Z)                    (* TConst (Integer v) : integer *)
  | CTReal (r : lreal)               (* TConst (LReal r)   : real *)
  | CTCastI (k : ikind) (v : Z)      (* TCast (false, Ctype (TInt k), TConst (Integer v)) *)
  | CTCastF (fk : fkind) (r : lreal) (* TCast (false, Ctype (TFloat fk), TConst (LReal r)) *)
  | CTCoerce (t : cterm).            (* mk_coerce: TCast (true, ltyp, t) *)

(* Value of a term as a rational.  A logic cast of an integer to a C
   integer type is the modular reduction [wrap] (_Bool: v <> 0); a
   C-float typed constant denotes its float (r_nearest); a coercion to
   integer / real does not change the value. *)
Fixpoint denote (t : cterm) : Q :=
  match t with
  | CTInt v => inject_Z v
  | CTReal r => lit_denote r
  | CTCastI k v => inject_Z (wrap k v)
  | CTCastF _ r => r_nearest r
  | CTCoerce u => denote u
  end.

Inductive ltarget : Type := ToInteger | ToReal.

(* Cil.fitsInInt: _Bool is treated as an 8-bit unsigned kind. *)
Definition fits_in_int_upstream (k : ikind) (v : Z) : bool :=
  match k with
  | IBool => (0 <=? v) && (v <=? 255)
  | _ => in_range k v
  end.

(* Cil.isExactFloat fk r = r.r_upper = r.r_lower && isFiniteFloat fk r.r_nearest *)
Definition is_exact_float_upstream (r : lreal) : bool :=
  Qeq_bool (r_upper r) (r_lower r) && r_finite r.

Definition numeric_coerce_upstream (lt : ltarget) (t : cterm) : cterm :=
  match lt, t with
  | ToInteger, CTInt _ => t
  | ToReal, CTReal _ => t
  | ToInteger, CTCastI k v =>
      if fits_in_int_upstream k v then CTInt v else CTCoerce t
  | ToReal, CTCastF fk r =>
      if is_exact_float_upstream r then CTReal r else CTCoerce t
  | _, CTCoerce _ => t
  | _, _ => CTCoerce t
  end.

(* Corrected guards: the constant must be in the range of the kind
   (_Bool: {0, 1}), and the value of the literal must be the float. *)
Definition fits_in_int (k : ikind) (v : Z) : bool := in_range k v.

Definition is_exact_float (r : lreal) : bool :=
  is_exact_float_upstream r && Qeq_bool (lit_denote r) (r_nearest r).

Definition numeric_coerce (lt : ltarget) (t : cterm) : cterm :=
  match lt, t with
  | ToInteger, CTInt _ => t
  | ToReal, CTReal _ => t
  | ToInteger, CTCastI k v =>
      if fits_in_int k v then CTInt v else CTCoerce t
  | ToReal, CTCastF fk r =>
      if is_exact_float r then CTReal r else CTCoerce t
  | _, CTCoerce _ => t
  | _, _ => CTCoerce t
  end.

Theorem numeric_coerce_preserves : forall lt t,
  (denote (numeric_coerce lt t) == denote t)%Q.
Proof.
  intros lt t. destruct lt, t; simpl; try reflexivity.
  - destruct (fits_in_int k v) eqn:E; simpl; [|reflexivity].
    unfold fits_in_int in E. rewrite (wrap_id k v E). reflexivity.
  - destruct (is_exact_float r) eqn:E; simpl; [|reflexivity].
    unfold is_exact_float in E. apply andb_prop in E as [_ E].
    apply Qeq_bool_eq in E. exact E.
Qed.

(* The corrected guards only remove casts that the upstream guards also
   remove: no precision is lost on the valid cases. *)
Theorem numeric_coerce_refines_upstream : forall lt t,
  numeric_coerce lt t <> numeric_coerce_upstream lt t ->
  numeric_coerce lt t = CTCoerce t.
Proof.
  intros lt t. destruct lt, t; simpl; try congruence.
  - unfold fits_in_int, fits_in_int_upstream.
    destruct (ikind_eq_dec k IBool) as [-> | Hk].
    + destruct (in_range IBool v) eqn:E; [|intros _; reflexivity].
      unfold in_range in E. simpl in E.
      apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1, E2.
      assert (H2 : (0 <=? v) && (v <=? 255) = true)
        by (apply andb_true_intro; split; apply Z.leb_le; lia).
      rewrite H2. intros H. exfalso. apply H. reflexivity.
    + replace (match k with IBool => (0 <=? v) && (v <=? 255) | _ => in_range k v end)
        with (in_range k v) by (destruct k; congruence).
      intros H. exfalso. apply H. reflexivity.
  - unfold is_exact_float.
    destruct (is_exact_float_upstream r); simpl;
      destruct (Qeq_bool (lit_denote r) (r_nearest r)); simpl; congruence.
Qed.

(* Upstream is correct on every in-range non-_Bool constant and on every
   literal whose value is its float. *)
Theorem numeric_coerce_upstream_ok_int : forall k v, k <> IBool ->
  numeric_coerce_upstream ToInteger (CTCastI k v) = numeric_coerce ToInteger (CTCastI k v).
Proof.
  intros k v Hk. simpl. unfold fits_in_int_upstream, fits_in_int.
  destruct k; try congruence; reflexivity.
Qed.

Theorem numeric_coerce_upstream_ok_real : forall fk r,
  Qeq_bool (lit_denote r) (r_nearest r) = true ->
  numeric_coerce_upstream ToReal (CTCastF fk r) = numeric_coerce ToReal (CTCastF fk r).
Proof.
  intros fk r H. simpl. unfold is_exact_float. rewrite H, andb_true_r. reflexivity.
Qed.

(* Suffixed ACSL literals (parse_float, "0.1f") are always exact. *)
Theorem suffixed_literal_exact : forall fk m e,
  is_exact_float (acsl_suffixed_literal fk m e) =
  is_exact_float_upstream (acsl_suffixed_literal fk m e).
Proof.
  intros fk m e. unfold is_exact_float, acsl_suffixed_literal, lit_denote.
  destruct (round_literal fk m e) as [v|]; cbn -[Qeq_bool];
    rewrite Qeq_bool_refl, andb_true_r; reflexivity.
Qed.

Theorem is_exact_float_spec : forall r,
  is_exact_float r = true ->
  (lit_denote r == r_nearest r)%Q /\
  (r_upper r == r_lower r)%Q /\
  r_finite r = true.
Proof.
  intros r H. unfold is_exact_float, is_exact_float_upstream in H.
  apply andb_prop in H as [Hu Hlit].
  apply andb_prop in Hu as [Hul Hfin].
  apply Qeq_bool_eq in Hlit. apply Qeq_bool_eq in Hul.
  repeat split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Machdep-aware integer range and truncation (#57 / #240) and        *)
(* ACSL wide/narrow character constant typing (#59).                  *)
(* ------------------------------------------------------------------ *)

Definition fits_in_width (is_bool signed : bool) (bits v : Z) : bool :=
  if is_bool then Z.eqb v 0 || Z.eqb v 1
  else if Z.ltb 0 bits then
    if signed then
      ((- 2 ^ (bits - 1)) <=? v) && (v <=? (2 ^ (bits - 1) - 1))
    else
      (0 <=? v) && (v <=? (2 ^ bits - 1))
  else false.

Definition truncate_int_width (is_bool signed : bool) (bits v : Z) : Z * bool :=
  if fits_in_width is_bool signed bits v then (v, false)
  else if is_bool then (1, true)
  else if Z.ltb 0 bits then
    let m := 2 ^ bits in
    let r := v mod m in
    let v' :=
      if signed then
        (if r <=? (2 ^ (bits - 1) - 1) then r else r - m)
      else r
    in (v', true)
  else (0, true).

Definition fits_in_width_upstream (is_bool signed : bool) (bits v : Z) : bool :=
  if is_bool then (0 <=? v) && (v <=? 255)
  else fits_in_width false signed bits v.

Definition truncate_int_width_upstream (is_bool signed : bool) (bits v : Z) : Z * bool :=
  if fits_in_width_upstream is_bool signed bits v then (v, false)
  else if Z.ltb 0 bits then
    let m := 2 ^ bits in
    let r := v mod m in
    let v' :=
      if is_bool then r
      else if signed then
        (if r <=? (2 ^ (bits - 1) - 1) then r else r - m)
      else r
    in (v', true)
  else (0, true).

Theorem fits_in_width_agrees_fits_in_int : forall k v,
  fits_in_width (match k with IBool => true | _ => false end) (ik_signed k) (ik_bits k) v =
  fits_in_int k v.
Proof.
  intros k v. unfold fits_in_width, fits_in_int, in_range.
  destruct k; simpl; try reflexivity.
  - destruct (Z.eqb_spec v 0), (Z.eqb_spec v 1); subst; try reflexivity.
    destruct (Z.leb_spec 0 v), (Z.leb_spec v 1); simpl; try lia; reflexivity.
Qed.

Theorem truncate_int_width_agrees_wrap : forall k v,
  fst (truncate_int_width (match k with IBool => true | _ => false end) (ik_signed k) (ik_bits k) v) =
  wrap k v.
Proof.
  intros k v.
  assert (Hfits : fits_in_width (match k with IBool => true | _ => false end) (ik_signed k) (ik_bits k) v = in_range k v).
  { rewrite fits_in_width_agrees_fits_in_int. reflexivity. }
  unfold truncate_int_width. rewrite Hfits.
  destruct (in_range k v) eqn:E.
  - simpl. symmetry. apply wrap_id. exact E.
  - destruct (ikind_eq_dec k IBool) as [-> | Hk].
    + simpl in *. destruct (Z.eqb_spec v 0); [discriminate | reflexivity].
    + replace (match k with IBool => true | _ => false end) with false by (destruct k; congruence).
      pose proof (ik_bits_pos k) as Hb.
      assert (Hlt : (0 <? ik_bits k) = true) by (apply Z.ltb_lt; lia).
      rewrite Hlt. simpl. rewrite (wrap_eq k Hk).
      destruct (pow_bits k) as [Hm Hh].
      unfold wrap_s. rewrite <- Hm.
      destruct (ik_signed k); reflexivity.
Qed.

Theorem truncate_int_width_in_range : forall is_bool signed bits v,
  0 < bits ->
  fits_in_width is_bool signed bits (fst (truncate_int_width is_bool signed bits v)) = true.
Proof.
  intros is_bool signed bits v Hbits.
  unfold truncate_int_width.
  destruct (fits_in_width is_bool signed bits v) eqn:E; [simpl; exact E |].
  destruct is_bool; [reflexivity |].
  assert (Hlt : (0 <? bits) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt. simpl. unfold fits_in_width. rewrite Hlt.
  assert (Hm : 2 ^ bits = 2 * 2 ^ (bits - 1)).
  { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
  assert (Hh : 0 < 2 ^ (bits - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct signed.
  - pose proof (wrap_s_range (2 ^ (bits - 1)) v Hh) as Hr.
    unfold wrap_s in Hr. rewrite <- Hm in Hr.
    destruct (Z.leb_spec (v mod 2 ^ bits) (2 ^ (bits - 1) - 1));
      apply andb_true_intro; split; apply Z.leb_le; lia.
  - pose proof (Z.mod_pos_bound v (2 ^ bits) ltac:(lia)) as Hr.
    apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Theorem truncate_int_width_flag : forall is_bool signed bits v,
  snd (truncate_int_width is_bool signed bits v) =
  negb (fits_in_width is_bool signed bits v).
Proof.
  intros is_bool signed bits v. unfold truncate_int_width.
  destruct (fits_in_width is_bool signed bits v); simpl;
    [reflexivity | destruct is_bool; [reflexivity | destruct (0 <? bits); reflexivity]].
Qed.

Theorem truncate_int_width_bool_nonzero : forall signed bits v,
  v <> 0 ->
  fst (truncate_int_width true signed bits v) = 1.
Proof.
  intros signed bits v Hv. unfold truncate_int_width, fits_in_width.
  destruct (Z.eqb_spec v 0); [contradiction |].
  destruct (Z.eqb_spec v 1); subst; reflexivity.
Qed.

Fixpoint multichar_reduce_go (radix acc : Z) (codes : list Z) : Z :=
  match codes with
  | nil => acc
  | cons c tl => multichar_reduce_go radix (acc * radix + c) tl
  end.

Definition type_acsl_wchar (signed : bool) (bits : Z) (codes : list Z) : Z :=
  let raw := if Z.ltb 0 bits then multichar_reduce_go (2 ^ bits) 0 codes else 0 in
  fst (truncate_int_width false signed bits raw).

Definition type_acsl_wchar_upstream (codes : list Z) : Z :=
  multichar_reduce_go (2 ^ 32) 0 codes.

Definition check_acsl_narrow_char_codes (codes : list Z) : bool :=
  forallb (fun v => (0 <=? v) && (v <=? 255)) codes.

Definition check_acsl_narrow_char_codes_upstream (_ : list Z) : bool := true.

Theorem type_acsl_wchar_in_range : forall signed bits codes,
  0 < bits ->
  fits_in_width false signed bits (type_acsl_wchar signed bits codes) = true.
Proof.
  intros signed bits codes Hbits. unfold type_acsl_wchar.
  apply truncate_int_width_in_range. exact Hbits.
Qed.

Theorem check_acsl_narrow_char_codes_sound : forall codes,
  check_acsl_narrow_char_codes codes = true ->
  Forall (fun v => 0 <= v <= 255) codes.
Proof.
  intros codes H. unfold check_acsl_narrow_char_codes in H.
  rewrite forallb_forall in H. apply Forall_forall.
  intros x Hin. specialize (H x Hin).
  apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition acsl_wchar_spec (f : list Z -> Z) : Prop :=
  forall codes, fits_in_width false true 32 (f codes) = true.

Theorem refute_buggy_acsl_wchar_trunc :
  ~ acsl_wchar_spec type_acsl_wchar_upstream.
Proof.
  intros H. specialize (H (cons 4294967295 nil)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_acsl_wchar_trunc_satisfies_spec :
  acsl_wchar_spec (type_acsl_wchar true 32).
Proof.
  intros codes. apply type_acsl_wchar_in_range. lia.
Qed.

Definition acsl_narrow_char_spec (f : list Z -> bool) : Prop :=
  forall codes, f codes = true -> Forall (fun v => 0 <= v <= 255) codes.

Theorem refute_buggy_acsl_narrow_char_range :
  ~ acsl_narrow_char_spec check_acsl_narrow_char_codes_upstream.
Proof.
  intros H. specialize (H (cons 256 nil) eq_refl).
  inversion H; subst. lia.
Qed.

Theorem fixed_acsl_narrow_char_range_satisfies_spec :
  acsl_narrow_char_spec check_acsl_narrow_char_codes.
Proof.
  exact check_acsl_narrow_char_codes_sound.
Qed.
