(** * CilLayout: composite, bit-field and array layout

    Model of [Cil.bitsSizeOf], [Cil.bitsOffset], [Cil.bytesAlignOf] and the
    struct / union layout of [cil.ml] (System V gcc rules, as configured by
    the [gcc_x86_64] and [gcc_x86_32] machdeps), at the level of field
    descriptors: each field carries the size and alignment of its type (a
    scalar, an array, a nested composite), an optional bit-field width and
    an optional [_Alignas] / [aligned(N)] request.

    - Ordinary members are placed at the next multiple of their alignment
      ([1] under [packed], raised by [_Alignas]).
    - A bit-field of width [w > 0] stays at the current bit unless it would
      cross a storage unit of its declared type, then moves to the next
      aligned unit; [packed] bit-fields are contiguous.
    - A zero-width bit-field moves to the next unit boundary of its type and
      contributes no alignment.
    - The size is the end of the last member rounded up to the alignment.

    Proved: placement is monotone and members do not overlap, ordinary
    members are aligned, the size is a multiple of the alignment and covers
    every member, a union is at least as large as each member; and the gcc
    and clang values measured by the C99 oracle (Part A). *)

From Stdlib Require Import ZArith Bool List Lia.
From CilVerified Require Import CilTypes.
Import ListNotations.
Open Scope Z_scope.

Definition align_up (x a : Z) : Z := if a <=? 0 then x else ((x + a - 1) / a) * a.

Lemma align_up_ge : forall x a, x <= align_up x a.
Proof.
  intros x a. unfold align_up. destruct (Z.leb_spec a 0); [lia|].
  pose proof (Z.div_mod (x + a - 1) a ltac:(lia)).
  pose proof (Z.mod_pos_bound (x + a - 1) a ltac:(lia)). nia.
Qed.

Lemma align_up_mod : forall x a, 0 < a -> align_up x a mod a = 0.
Proof.
  intros x a H. unfold align_up. destruct (Z.leb_spec a 0); [lia|].
  apply Z.mod_mul; lia.
Qed.

Lemma align_up_lt : forall x a, 0 < a -> align_up x a < x + a.
Proof.
  intros x a H. unfold align_up. destruct (Z.leb_spec a 0); [lia|].
  pose proof (Z.div_mod (x + a - 1) a ltac:(lia)).
  pose proof (Z.mod_pos_bound (x + a - 1) a ltac:(lia)). nia.
Qed.

(** ------------------------------------------------------------------------- *)
(** Field descriptors and placement                                           *)
(** ------------------------------------------------------------------------- *)

Record fdesc : Type := mk_fdesc {
  fd_size : Z;            (** bytes of the member's type *)
  fd_align : Z;           (** natural alignment of the member's type *)
  fd_bits : option Z;     (** bit-field width *)
  fd_alignas : Z          (** [_Alignas] / [aligned(N)], 0 when absent *)
}.

Definition fd_wf (f : fdesc) : Prop :=
  0 <= fd_size f /\ 1 <= fd_align f /\ 0 <= fd_alignas f /\
  match fd_bits f with Some w => 0 <= w <= 8 * fd_size f | None => True end.

Definition eff_align (packed : bool) (f : fdesc) : Z :=
  Z.max (if packed then 1 else fd_align f) (fd_alignas f).

(** Bit offset and width of a member placed at bit [cur].  An unpacked
    bit-field stays at [cur] when it fits in one aligned storage unit of its
    type or, when the type is less aligned than it is wide (x86_32
    [long long]: 4-aligned, 8 wide), when it spans no more alignment units
    than the type has (gcc, measured with [gcc -m32]); a packed one is placed
    at the next bit; a zero-width one pads to the alignment of its type even
    in a packed structure. *)
Definition place (packed : bool) (cur : Z) (f : fdesc) : Z * Z :=
  match fd_bits f with
  | None => (align_up cur (8 * eff_align packed f), 8 * fd_size f)
  | Some w =>
      if w =? 0 then (align_up cur (8 * fd_align f), 0)
      else if packed then (cur, w)
      else let u := 8 * fd_size f in
           let a := 8 * fd_align f in
           if (cur mod u) + w <=? u then (cur, w)
           else if (fd_align f <? fd_size f) && ((cur + w + a - 1) / a - cur / a <=? u / a) then (cur, w)
           else (align_up cur a, w)
  end.

Definition contrib_align (packed : bool) (f : fdesc) : Z :=
  match fd_bits f with
  | Some w => if w =? 0 then 1 else eff_align packed f
  | None => eff_align packed f
  end.

Fixpoint layout_from (packed : bool) (cur : Z) (fs : list fdesc) : list (Z * Z) * Z :=
  match fs with
  | [] => ([], cur)
  | f :: r =>
      let '(off, w) := place packed cur f in
      let '(l, e) := layout_from packed (off + w) r in
      ((off, w) :: l, e)
  end.

Definition struct_align (packed : bool) (alignas : Z) (fs : list fdesc) : Z :=
  fold_right Z.max (Z.max 1 alignas) (map (contrib_align packed) fs).

Definition struct_end_bits (packed : bool) (fs : list fdesc) : Z := snd (layout_from packed 0 fs).

Definition struct_size (packed : bool) (alignas : Z) (fs : list fdesc) : Z :=
  align_up ((struct_end_bits packed fs + 7) / 8) (struct_align packed alignas fs).

Definition field_offsets (packed : bool) (fs : list fdesc) : list (Z * Z) := fst (layout_from packed 0 fs).

(** Byte offset of member [i] ([offsetof]). *)
Definition offsetof (packed : bool) (fs : list fdesc) (i : nat) : Z :=
  fst (nth i (field_offsets packed fs) (0, 0)) / 8.

(** Unions: every member at offset 0. *)
Definition member_bytes (f : fdesc) : Z :=
  match fd_bits f with Some w => (w + 7) / 8 | None => fd_size f end.

Definition union_size (packed : bool) (alignas : Z) (fs : list fdesc) : Z :=
  align_up (fold_right Z.max 0 (map member_bytes fs)) (struct_align packed alignas fs).

(** ------------------------------------------------------------------------- *)
(** Invariants                                                                *)
(** ------------------------------------------------------------------------- *)

Lemma eff_align_pos : forall p f, fd_wf f -> 1 <= eff_align p f.
Proof. intros p f [_ [H _]]. unfold eff_align. destruct p; lia. Qed.

Lemma place_ge : forall p cur f, fd_wf f -> cur <= fst (place p cur f) /\ 0 <= snd (place p cur f).
Proof.
  intros p cur f Hf. pose proof (eff_align_pos p f Hf) as Ha.
  destruct Hf as [Hs [Hal [_ Hb]]]. unfold place. revert Hb.
  destruct (fd_bits f) as [w|]; intro Hb.
  - destruct (Z.eqb_spec w 0); [cbn [fst snd]; split; [apply align_up_ge | lia]|].
    destruct p; [cbn [fst snd]; lia|].
    destruct (_ <=? _); [|destruct (_ && _)]; cbn [fst snd]; split; try lia; apply align_up_ge.
  - cbn [fst snd]. split; [apply align_up_ge | lia].
Qed.

(** Members are laid out in order without overlap: each starts at or after
    the end of the previous one. *)
Fixpoint ordered (cur : Z) (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (o, w) :: r => cur <= o /\ 0 <= w /\ ordered (o + w) r
  end.

Theorem layout_ordered : forall p fs cur, Forall fd_wf fs ->
  ordered cur (fst (layout_from p cur fs)) /\
  (forall o w, In (o, w) (fst (layout_from p cur fs)) -> o + w <= snd (layout_from p cur fs)) /\
  cur <= snd (layout_from p cur fs).
Proof.
  intros p fs. induction fs as [|f r IH]; intros cur Hall.
  - simpl. repeat split; [intros o w []|lia].
  - inversion Hall as [|? ? Hf Hr]; subst. simpl.
    destruct (place p cur f) as [off w] eqn:Pl.
    pose proof (place_ge p cur f Hf) as Hge. rewrite Pl in Hge. simpl in Hge.
    destruct (layout_from p (off + w) r) as [l e] eqn:Lr.
    destruct (IH (off + w) Hr) as [Ho [Hin He]]. rewrite Lr in Ho, Hin, He. simpl in *.
    split; [split; [lia | split; [lia | exact Ho]]|].
    split; [|lia].
    intros o w' [E|Hi]; [inversion E; subst; lia | apply Hin; exact Hi].
Qed.

Lemma layout_length : forall p fs c, length (fst (layout_from p c fs)) = length fs.
Proof.
  intros p fs. induction fs as [|f r IHr]; intro c; simpl; [reflexivity|].
  destruct (place p c f) as [o w]. destruct (layout_from p (o + w) r) as [l' e] eqn:E.
  simpl. f_equal. specialize (IHr (o + w)). rewrite E in IHr. exact IHr.
Qed.

Lemma layout_from_app : forall p pre post c,
  fst (layout_from p c (pre ++ post)) =
    fst (layout_from p c pre) ++ fst (layout_from p (snd (layout_from p c pre)) post) /\
  snd (layout_from p c (pre ++ post)) =
    snd (layout_from p (snd (layout_from p c pre)) post).
Proof.
  intros p pre post. induction pre as [|f r IH]; intro c; simpl; [split; reflexivity|].
  destruct (place p c f) as [o w].
  destruct (layout_from p (o + w) (r ++ post)) as [l1 e1] eqn:E1.
  destruct (layout_from p (o + w) r) as [l2 e2] eqn:E2.
  destruct (layout_from p e2 post) as [l3 e3] eqn:E3.
  specialize (IH (o + w)). rewrite E1, E2 in IH. simpl in IH. rewrite E3 in IH. simpl in *.
  destruct IH as [-> ->]. rewrite E3. split; reflexivity.
Qed.

(** Two distinct members never overlap. *)
Theorem layout_no_overlap : forall p fs i j, Forall fd_wf fs -> (i < j)%nat ->
  (j < length fs)%nat ->
  let l := field_offsets p fs in
  fst (nth i l (0, 0)) + snd (nth i l (0, 0)) <= fst (nth j l (0, 0)).
Proof.
  intros p fs i j Hall Hij Hj l.
  assert (Gen : forall l cur, ordered cur l -> forall i j, (i < j)%nat -> (j < length l)%nat ->
            fst (nth i l (0, 0)) + snd (nth i l (0, 0)) <= fst (nth j l (0, 0))).
  { clear. intros l. induction l as [|[o w] r IH]; intros cur Ho i j Hij Hj; simpl in *; [lia|].
    destruct Ho as [H1 [H2 H3]].
    assert (Later : forall k, (k < length r)%nat -> o + w <= fst (nth k r (0, 0))).
    { clear -H3. revert o w H3. induction r as [|[o' w'] r' IHr]; intros o w H3 k Hk; simpl in *; [lia|].
      destruct H3 as [A [B C]]. destruct k as [|k]; simpl; [lia|].
      specialize (IHr o' w' C k ltac:(lia)). lia. }
    destruct i as [|i]; destruct j as [|j]; try lia.
    - simpl. apply Later. lia.
    - simpl. apply (IH (o + w) H3 i j); lia. }
  pose proof (layout_length p fs 0) as Len.
  apply (Gen l 0); [apply (proj1 (layout_ordered p fs 0 Hall)) | exact Hij | unfold l, field_offsets; lia].
Qed.

(** Ordinary members are aligned to their effective alignment. *)
Theorem layout_aligned : forall p fs cur, Forall fd_wf fs ->
  Forall2 (fun f ow => fd_bits f = None -> fst ow mod (8 * eff_align p f) = 0)
          fs (fst (layout_from p cur fs)).
Proof.
  intros p fs. induction fs as [|f r IH]; intros cur Hall; simpl; [constructor|].
  inversion Hall as [|? ? Hf Hr]; subst.
  destruct (place p cur f) as [off w] eqn:Pl.
  destruct (layout_from p (off + w) r) as [l e] eqn:Lr. simpl.
  constructor.
  - intro Hn. unfold place in Pl. rewrite Hn in Pl. inversion Pl; subst. cbn [fst].
    pose proof (eff_align_pos p f Hf) as Hpos. apply align_up_mod. change (0 < 8 * eff_align p f). lia.
  - specialize (IH (off + w) Hr). rewrite Lr in IH. exact IH.
Qed.

Lemma fold_max_ge_init : forall l a, a <= fold_right Z.max a l.
Proof. intros l a; induction l as [|x r IH]; simpl; lia. Qed.

Lemma struct_align_pos : forall p al fs, 1 <= struct_align p al fs.
Proof. intros. unfold struct_align. pose proof (fold_max_ge_init (map (contrib_align p) fs) (Z.max 1 al)). lia. Qed.

(** The size is a multiple of the alignment (arrays of the type stay
    aligned). *)
Theorem struct_size_aligned : forall p al fs,
  struct_size p al fs mod struct_align p al fs = 0.
Proof. intros. unfold struct_size. apply align_up_mod. pose proof (struct_align_pos p al fs); lia. Qed.

(** The size covers every member. *)
Theorem struct_size_covers : forall p al fs o w, Forall fd_wf fs ->
  In (o, w) (field_offsets p fs) -> o + w <= 8 * struct_size p al fs.
Proof.
  intros p al fs o w Hall Hin.
  destruct (layout_ordered p fs 0 Hall) as [_ [Hend _]].
  specialize (Hend o w Hin). unfold struct_size, struct_end_bits.
  pose proof (align_up_ge ((snd (layout_from p 0 fs) + 7) / 8) (struct_align p al fs)).
  pose proof (Z.div_mod (snd (layout_from p 0 fs) + 7) 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound (snd (layout_from p 0 fs) + 7) 8 ltac:(lia)). lia.
Qed.

Lemma fold_max_ge_elem : forall l a x, In x l -> x <= fold_right Z.max a l.
Proof. intros l a x; induction l as [|y r IH]; simpl; [tauto|]. intros [->|H]; [lia|]. specialize (IH H); lia. Qed.

(** A union is at least as large as each of its members. *)
Theorem union_size_ge_member : forall p al fs f, In f fs -> member_bytes f <= union_size p al fs.
Proof.
  intros p al fs f Hin. unfold union_size.
  pose proof (fold_max_ge_elem (map member_bytes fs) 0 (member_bytes f) (in_map _ _ _ Hin)).
  pose proof (align_up_ge (fold_right Z.max 0 (map member_bytes fs)) (struct_align p al fs)). lia.
Qed.

Theorem union_size_aligned : forall p al fs, union_size p al fs mod struct_align p al fs = 0.
Proof. intros. unfold union_size. apply align_up_mod. pose proof (struct_align_pos p al fs); lia. Qed.

(** Arrays: [sizeof (T[n]) = n * sizeof T], alignment of [T]; a flexible
    array member has size 0. *)
Definition array_fd (elem : fdesc) (n : Z) : fdesc :=
  mk_fdesc (fd_size elem * Z.max 0 n) (fd_align elem) None 0.

Theorem array_size : forall elem n, 0 <= n -> fd_size (array_fd elem n) = n * fd_size elem.
Proof. intros. simpl. rewrite Z.max_r by lia. lia. Qed.

(** ------------------------------------------------------------------------- *)
(** Scalars of a machdep and the gcc / clang ground truth                     *)
(** ------------------------------------------------------------------------- *)

Definition int_fd (md : machdep) (k : ikind) : fdesc := mk_fdesc (ik_size md k) (ik_align md k) None 0.
Definition bit_fd (md : machdep) (k : ikind) (w : Z) : fdesc := mk_fdesc (ik_size md k) (ik_align md k) (Some w) 0.
Definition raw_fd (size align : Z) : fdesc := mk_fdesc size align None 0.
Definition raw_bit_fd (size align w : Z) : fdesc := mk_fdesc size align (Some w) 0.
Definition with_alignas (f : fdesc) (n : Z) : fdesc := mk_fdesc (fd_size f) (fd_align f) (fd_bits f) n.

Definition md := x86_64.
Definition c8 := int_fd md IChar.

(** The 29 layout facts of the C99 oracle (gcc 14.2.0 and clang 19.1.7,
    [-O0] and [-O2], x86_64), computed by the model. *)
Theorem gcc_layout_facts :
  (* S1 { unsigned a:31; unsigned b:1; } *)
  struct_size false 0 [bit_fd md IUInt 31; bit_fd md IUInt 1] = 4 /\
  (* S2 { char c; int :0; char d; } *)
  struct_size false 0 [c8; bit_fd md IInt 0; c8] = 5 /\
  offsetof false [c8; bit_fd md IInt 0; c8] 2 = 4 /\
  (* S3 { char c; long long x:33; char d; } *)
  struct_size false 0 [c8; bit_fd md ILongLong 33; c8] = 8 /\
  offsetof false [c8; bit_fd md ILongLong 33; c8] 2 = 6 /\
  (* S4 packed { char c; int x; } *)
  struct_size true 0 [c8; int_fd md IInt] = 5 /\
  struct_align true 0 [c8; int_fd md IInt] = 1 /\
  (* S5 { char c; _Alignas(16) int x; } *)
  struct_size false 0 [c8; with_alignas (int_fd md IInt) 16] = 32 /\
  offsetof false [c8; with_alignas (int_fd md IInt) 16] 1 = 16 /\
  (* S6 { char c; struct { int a; char b; }; char e; } *)
  struct_size false 0 [c8; raw_fd (struct_size false 0 [int_fd md IInt; c8])
                                  (struct_align false 0 [int_fd md IInt; c8]); c8] = 16 /\
  offsetof false [c8; raw_fd 8 4; c8] 2 = 12 /\
  (* S7 { short a:9; short b:9; short c:9; } *)
  struct_size false 0 [bit_fd md IShort 9; bit_fd md IShort 9; bit_fd md IShort 9] = 6 /\
  (* S8 { char a; long long b:5; } *)
  struct_size false 0 [c8; bit_fd md ILongLong 5] = 8 /\
  struct_align false 0 [c8; bit_fd md ILongLong 5] = 8 /\
  (* U1 { char c[5]; int i; } *)
  union_size false 0 [array_fd c8 5; int_fd md IInt] = 8 /\
  (* S9 { int n; char data[]; } *)
  struct_size false 0 [int_fd md IInt; array_fd c8 0] = 4 /\
  offsetof false [int_fd md IInt; array_fd c8 0] 1 = 4 /\
  (* S10 { char a; __int128 b:70; } *)
  struct_size false 0 [c8; raw_bit_fd 16 16 70] = 16 /\
  struct_align false 0 [c8; raw_bit_fd 16 16 70] = 16 /\
  (* S11 { _Bool a:1; _Bool b:1; char c; } *)
  struct_size false 0 [bit_fd md IBool 1; bit_fd md IBool 1; c8] = 2 /\
  offsetof false [bit_fd md IBool 1; bit_fd md IBool 1; c8] 2 = 1 /\
  (* S12 { char a:3; int b:30; } *)
  struct_size false 0 [bit_fd md IChar 3; bit_fd md IInt 30] = 8 /\
  (* S13 { int a; } __attribute__((aligned(32))) *)
  struct_size false 32 [int_fd md IInt] = 32 /\
  (* S14 { char a; struct S13 s; } *)
  struct_size false 0 [c8; raw_fd 32 32] = 64 /\
  offsetof false [c8; raw_fd 32 32] 1 = 32.
Proof. repeat split; reflexivity. Qed.

(** [x86_32]: [long long] members are 4-aligned. *)
Theorem x86_32_layout_facts :
  struct_size false 0 [int_fd x86_32 IChar; int_fd x86_32 ILongLong] = 12 /\
  struct_size false 0 [int_fd x86_32 IChar; int_fd x86_32 ILong] = 8 /\
  (* gcc -m32: { long long a : 18; unsigned b : 31; long long c : 10; } puts
     c at bit 63 (it spans two 4-byte units, as many as long long has) *)
  nth 2 (field_offsets false [bit_fd x86_32 ILongLong 18; bit_fd x86_32 IUInt 31;
                              bit_fd x86_32 ILongLong 10]) (0, 0) = (63, 10) /\
  (* gcc -m32: { int a : 25; char b; unsigned long long c : 29; } has size 12,
     c at bit 40 *)
  struct_size false 0 [bit_fd x86_32 IInt 25; int_fd x86_32 IChar; bit_fd x86_32 IULongLong 29] = 12 /\
  nth 2 (field_offsets false [bit_fd x86_32 IInt 25; int_fd x86_32 IChar;
                              bit_fd x86_32 IULongLong 29]) (0, 0) = (40, 29).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Upstream placement (Cil.offsetOfFieldAcc_GCC)                              *)
(* ========================================================================= *)

(** Upstream aligns bit-fields with [ftypeAlign = 8 * bytesAlignOfField],
    which is 8 bits for every member of a packed structure: a zero-width
    bit-field pads to a byte instead of the alignment of its type, and a
    nonzero one that would span more bytes than its type is moved to the
    next byte instead of being placed at the next bit.  Unpacked (an unnamed
    bit-field carries no [_Alignas]) and for ordinary members it coincides
    with [place]. *)
Definition place_upstream (packed : bool) (cur : Z) (f : fdesc) : Z * Z :=
  match fd_bits f with
  | Some w =>
      if w =? 0 then (align_up cur (8 * (if packed then 1 else fd_align f)), 0)
      else if packed then
        (if (cur + w + 7) / 8 - cur / 8 <=? fd_size f then (cur, w) else (align_up cur 8, w))
      else place packed cur f
  | None => place packed cur f
  end.

Fixpoint layout_from_upstream (packed : bool) (cur : Z) (fs : list fdesc) : list (Z * Z) * Z :=
  match fs with
  | [] => ([], cur)
  | f :: r =>
      let '(off, w) := place_upstream packed cur f in
      let '(l, e) := layout_from_upstream packed (off + w) r in
      ((off, w) :: l, e)
  end.

Definition struct_size_upstream (packed : bool) (alignas : Z) (fs : list fdesc) : Z :=
  align_up ((snd (layout_from_upstream packed 0 fs) + 7) / 8) (struct_align packed alignas fs).

Definition field_offsets_upstream (packed : bool) (fs : list fdesc) : list (Z * Z) :=
  fst (layout_from_upstream packed 0 fs).

Lemma place_upstream_unpacked : forall cur f, place_upstream false cur f = place false cur f.
Proof.
  intros cur f. unfold place_upstream, place.
  destruct (fd_bits f) as [w|]; [|reflexivity].
  destruct (w =? 0); reflexivity.
Qed.

Lemma layout_from_upstream_unpacked : forall fs cur,
  layout_from_upstream false cur fs = layout_from false cur fs.
Proof.
  induction fs as [|f r IH]; intros cur; [reflexivity|].
  simpl. rewrite place_upstream_unpacked.
  destruct (place false cur f) as [off w]. rewrite IH. reflexivity.
Qed.

(** Without [packed], upstream computes the verified layout. *)
Theorem upstream_layout_unpacked_agree : forall alignas fs,
  struct_size_upstream false alignas fs = struct_size false alignas fs /\
  field_offsets_upstream false fs = field_offsets false fs.
Proof.
  intros alignas fs. unfold struct_size_upstream, struct_size, struct_end_bits,
    field_offsets_upstream, field_offsets.
  rewrite layout_from_upstream_unpacked. split; reflexivity.
Qed.
