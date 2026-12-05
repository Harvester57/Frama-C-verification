(** * RichMemTypes: frozen foundation of [RichEngine_core].

    Types, well-formedness predicates and concretizations of the rich
    memory layer: typed periodic slices carrying [CvalueVerified] values
    with [{ v_init; v_esc }] flags (integers, IEEE-754 floats and 64-bit
    pointers), per-block offsetmaps, the multi-block model with an exact
    allocation frontier, and the static analysis context (composite
    environment, variable maps, function table).

    The concrete side is upstream CompCert 3.18, unmodified: memories are
    [Memory.Mem.mem] (whose contents are [Memdata.memval]: [Undef], [Byte],
    [Fragment]), cells are observed through [Mem.load] at a
    [AST.memory_chunk], and written through [Mem.store].  Section 6 states
    the memval-level facts the abstraction relies on (a stored pointer is
    eight [Fragment]s, a stored float is eight [Byte]s).

    Conventions (shared with [EngineVerified.EngineTypes]):
    - a CompCert block [blk] is the base [Z.pos blk] ([engine_bm]);
    - [Vint] / [Vlong] contents of a slice are read signed exactly when
      its [rs_sg] flag is [true];
    - offsets and sizes of this layer are in bytes. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge
  CvalOffsetmapBridge.
From EngineVerified Require Import EngineTypes.
From EngineVerified Require EvalExprs.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation ctop := CvalSpec.cv_top.
Local Abbreviation cvou := CvalOffsetmapBridge.cval_or_uninit.
Local Abbreviation mk_cvou := CvalOffsetmapBridge.mk_cvou.
Local Abbreviation cvou_flags := CvalOffsetmapBridge.cvou_flags.
Local Abbreviation cvou_val := CvalOffsetmapBridge.cvou_val.

(** ========================================================================= *)
(** Section 1: Slices, offsetmaps, blocks and models                          *)
(** ========================================================================= *)

(** A periodic slice: [rs_count] consecutive cells of chunk [rs_chunk]
    starting at byte offset [rs_ofs]; every cell is described by [rs_val]. *)
Record rich_slice : Type := mk_rs {
  rs_ofs : Z;
  rs_count : Z;
  rs_chunk : memory_chunk;
  rs_sg : bool;
  rs_val : cvou
}.

Definition rich_offsetmap : Type := list rich_slice.

Record rich_block : Type := mk_rb {
  rb_size : Z;
  rb_map : rich_offsetmap
}.

(** [RMMap next blocks dead]: the allocation frontier is exactly [next];
    [blocks] describes some live blocks (a block that is not listed is
    unconstrained); [dead] lists bases that were freed (callee frames). *)
Inductive rich_model : Type :=
| RMBottom
| RMTop
| RMMap (next : positive) (blocks : list (Z * rich_block)) (dead : list Z).

Fixpoint bl_find (b : Z) (l : list (Z * rich_block)) : option rich_block :=
  match l with
  | [] => None
  | (k, x) :: r => if Z.eqb k b then Some x else bl_find b r
  end.

Definition bl_remove (b : Z) (l : list (Z * rich_block)) : list (Z * rich_block) :=
  filter (fun kx => negb (Z.eqb (fst kx) b)) l.

Definition bl_set (b : Z) (x : rich_block) (l : list (Z * rich_block))
    : list (Z * rich_block) :=
  (b, x) :: bl_remove b l.

Lemma bl_find_in : forall b l x, bl_find b l = Some x -> In (b, x) l.
Proof.
  induction l as [| [k y] r IH]; intros x H; cbn [bl_find] in H; [discriminate H|].
  destruct (Z.eqb_spec k b) as [E | E].
  - injection H as <-. subst k. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma bl_find_remove : forall b b' l,
  bl_find b' (bl_remove b l) = if Z.eqb b b' then None else bl_find b' l.
Proof.
  induction l as [| [k y] r IH]; cbn [bl_remove filter bl_find fst].
  - destruct (Z.eqb b b'); reflexivity.
  - fold (bl_remove b r). destruct (Z.eqb_spec k b) as [E | E]; cbn [negb].
    + subst k. rewrite IH. destruct (Z.eqb_spec b b'); reflexivity.
    + cbn [bl_find]. rewrite IH.
      destruct (Z.eqb_spec k b') as [E2 | E2]; [|reflexivity].
      subst k. destruct (Z.eqb_spec b b'); [congruence | reflexivity].
Qed.

Lemma bl_find_set : forall b b' x l,
  bl_find b' (bl_set b x l) = if Z.eqb b b' then Some x else bl_find b' l.
Proof.
  intros b b' x l. unfold bl_set. cbn [bl_find].
  destruct (Z.eqb_spec b b') as [E | E]; [reflexivity|].
  rewrite bl_find_remove. destruct (Z.eqb_spec b b'); [contradiction | reflexivity].
Qed.

(** ========================================================================= *)
(** Section 2: Supported chunks                                               *)
(** ========================================================================= *)

Definition chunk_ok (c : memory_chunk) : bool :=
  match c with
  | Many32 | Many64 => false
  | _ => true
  end.

Definition chunk_eqb (a b : memory_chunk) : bool :=
  if chunk_eq a b then true else false.

Lemma chunk_eqb_eq : forall a b, chunk_eqb a b = true -> a = b.
Proof. intros a b H. unfold chunk_eqb in H. destruct (chunk_eq a b); [assumption | discriminate H]. Qed.

Lemma chunk_eqb_refl : forall a, chunk_eqb a a = true.
Proof. intros a. unfold chunk_eqb. destruct (chunk_eq a a); [reflexivity | contradiction]. Qed.

Lemma chunk_ok_align : forall c, chunk_ok c = true -> align_chunk c = size_chunk c.
Proof. intros c H. destruct c; try discriminate H; reflexivity. Qed.

Lemma size_chunk_pos' : forall c, 0 < size_chunk c.
Proof. intros c. pose proof (size_chunk_pos c). lia. Qed.

(** ========================================================================= *)
(** Section 3: Concretization of values with flags                            *)
(** ========================================================================= *)

(** [gamma_cvou dead sg x v]: [v] is a possible result of [Mem.load] on a
    cell described by [x].  [Vundef] requires the [v_init] flag to be
    cleared; a defined value is described by the [cval]; a pointer into a
    base of [dead] requires the [v_esc] flag to be set. *)
Definition gamma_cvou (dead : list Z) (sg : bool) (x : cvou) (v : val) : Prop :=
  (v = Vundef -> v_init (cvou_flags x) = false) /\
  (v <> Vundef -> gcc sg (cvou_val x) v) /\
  (v_esc (cvou_flags x) = false -> forall b o, v = Vptr b o -> ~ In (Z.pos b) dead).

Definition wf_cvou (x : cvou) : Prop := wfc (cvou_val x).

Definition cvou_top : cvou := mk_cvou (mk_v_flags false true) ctop.

Definition cvou_bot : cvou := mk_cvou (mk_v_flags true false) CvalSpec.cv_bottom.

Lemma cvou_top_wf : wf_cvou cvou_top.
Proof. apply CvalSpec.cv_top_wf. Qed.

Lemma cvou_bot_wf : wf_cvou cvou_bot.
Proof. apply CvalSpec.cv_bottom_wf. Qed.

Lemma gamma_cvou_top : forall dead sg v, gamma_cvou dead sg cvou_top v.
Proof.
  intros dead sg v. split; [|split]; cbn.
  - reflexivity.
  - intros H. apply EvalExprs.gcc_ctop. exact H.
  - discriminate.
Qed.

Lemma gcc_lift : forall sg (c1 c2 : acv),
  (forall c, gcv c1 c -> gcv c2 c) -> forall v, gcc sg c1 v -> gcc sg c2 v.
Proof.
  intros sg c1 c2 H v. unfold CvalCompCertBridge.gamma_cc_val.
  destruct v; auto.
Qed.

Lemma gcc_lift2 : forall sg (c1 c2 c3 : acv),
  (forall c, gcv c1 c -> gcv c2 c -> gcv c3 c) ->
  forall v, gcc sg c1 v -> gcc sg c2 v -> gcc sg c3 v.
Proof.
  intros sg c1 c2 c3 H v. unfold CvalCompCertBridge.gamma_cc_val.
  destruct v; auto.
Qed.

Lemma gcc_join_l : forall sg c1 c2 v,
  wfc c1 -> wfc c2 -> gcc sg c1 v -> gcc sg (CvalLattice.cv_join engine_sc c1 c2) v.
Proof.
  intros sg c1 c2 v W1 W2. apply gcc_lift. intros c G.
  apply CvalLattice.cv_join_sound; auto.
Qed.

Lemma gcc_join_r : forall sg c1 c2 v,
  wfc c1 -> wfc c2 -> gcc sg c2 v -> gcc sg (CvalLattice.cv_join engine_sc c1 c2) v.
Proof.
  intros sg c1 c2 v W1 W2. apply gcc_lift. intros c G.
  apply CvalLattice.cv_join_sound; auto.
Qed.

Lemma gcc_widen_l : forall sg hints c1 c2 v,
  wfc c1 -> wfc c2 -> gcc sg c1 v ->
  gcc sg (CvalLattice.cv_widen engine_sc hints c1 c2) v.
Proof.
  intros sg hints c1 c2 v W1 W2. apply gcc_lift. intros c G.
  apply CvalLattice.cv_widen_sound; auto.
Qed.

Lemma gcc_widen_r : forall sg hints c1 c2 v,
  wfc c1 -> wfc c2 -> gcc sg c2 v ->
  gcc sg (CvalLattice.cv_widen engine_sc hints c1 c2) v.
Proof.
  intros sg hints c1 c2 v W1 W2. apply gcc_lift. intros c G.
  apply CvalLattice.cv_widen_sound; auto.
Qed.

Lemma gcc_narrow : forall sg c1 c2 v,
  wfc c1 -> wfc c2 -> gcc sg c1 v -> gcc sg c2 v ->
  gcc sg (CvalLattice.cv_narrow c1 c2) v.
Proof.
  intros sg c1 c2 v W1 W2. apply gcc_lift2. intros c G1 G2.
  eapply CvalLattice.cv_narrow_sound; eauto.
Qed.

Lemma gcc_incl : forall sg c1 c2 v,
  wfc c1 -> wfc c2 -> CvalLattice.cv_is_included c1 c2 = true ->
  gcc sg c1 v -> gcc sg c2 v.
Proof.
  intros sg c1 c2 v W1 W2 H. apply gcc_lift. intros c G.
  exact (CvalLattice.cv_is_included_sound engine_sc c1 c2 W1 W2 H c G).
Qed.

Definition cvou_join (a b : cvou) : cvou := CvalOffsetmapBridge.cvou_join engine_sc a b.

Definition cvou_widen (hints : list Z) (a b : cvou) : cvou :=
  CvalOffsetmapBridge.cvou_widen engine_sc hints a b.

Definition cvou_narrow (a b : cvou) : cvou := CvalOffsetmapBridge.cvou_narrow a b.

Definition cvou_incl (a b : cvou) : bool := CvalOffsetmapBridge.cvou_is_included a b.

Lemma cvou_join_wf : forall a b, wf_cvou a -> wf_cvou b -> wf_cvou (cvou_join a b).
Proof. intros a b Wa Wb. apply CvalLattice.cv_join_wf; assumption. Qed.

Lemma cvou_widen_wf : forall h a b, wf_cvou a -> wf_cvou b -> wf_cvou (cvou_widen h a b).
Proof. intros h a b Wa Wb. apply CvalLattice.cv_widen_wf; assumption. Qed.

Lemma cvou_narrow_wf : forall a b, wf_cvou a -> wf_cvou b -> wf_cvou (cvou_narrow a b).
Proof.
  intros a b Wa Wb. apply CvalLattice.cv_narrow_wf; try assumption. apply EvalExprs.sc_ge0.
Qed.

Lemma gamma_cvou_join_l : forall dead sg a b v,
  wf_cvou a -> wf_cvou b -> gamma_cvou dead sg a v -> gamma_cvou dead sg (cvou_join a b) v.
Proof.
  intros dead sg a b v Wa Wb (H1 & H2 & H3). split; [|split]; cbn.
  - intros E. rewrite (H1 E). reflexivity.
  - intros E. apply gcc_join_l; auto.
  - intros E. apply orb_false_elim in E. destruct E as [E _]. exact (H3 E).
Qed.

Lemma gamma_cvou_join_r : forall dead sg a b v,
  wf_cvou a -> wf_cvou b -> gamma_cvou dead sg b v -> gamma_cvou dead sg (cvou_join a b) v.
Proof.
  intros dead sg a b v Wa Wb (H1 & H2 & H3). split; [|split]; cbn.
  - intros E. rewrite (H1 E). apply andb_false_r.
  - intros E. apply gcc_join_r; auto.
  - intros E. apply orb_false_elim in E. destruct E as [_ E]. exact (H3 E).
Qed.

Lemma gamma_cvou_widen_l : forall dead sg h a b v,
  wf_cvou a -> wf_cvou b -> gamma_cvou dead sg a v ->
  gamma_cvou dead sg (cvou_widen h a b) v.
Proof.
  intros dead sg h a b v Wa Wb (H1 & H2 & H3). split; [|split]; cbn.
  - intros E. rewrite (H1 E). reflexivity.
  - intros E. apply gcc_widen_l; auto.
  - intros E. apply orb_false_elim in E. destruct E as [E _]. exact (H3 E).
Qed.

Lemma gamma_cvou_widen_r : forall dead sg h a b v,
  wf_cvou a -> wf_cvou b -> gamma_cvou dead sg b v ->
  gamma_cvou dead sg (cvou_widen h a b) v.
Proof.
  intros dead sg h a b v Wa Wb (H1 & H2 & H3). split; [|split]; cbn.
  - intros E. rewrite (H1 E). apply andb_false_r.
  - intros E. apply gcc_widen_r; auto.
  - intros E. apply orb_false_elim in E. destruct E as [_ E]. exact (H3 E).
Qed.

Lemma gamma_cvou_narrow : forall dead sg a b v,
  wf_cvou a -> wf_cvou b -> gamma_cvou dead sg a v -> gamma_cvou dead sg b v ->
  gamma_cvou dead sg (cvou_narrow a b) v.
Proof.
  intros dead sg a b v Wa Wb (A1 & A2 & A3) (B1 & B2 & B3). split; [|split]; cbn.
  - intros E. rewrite (A1 E), (B1 E). reflexivity.
  - intros E. apply gcc_narrow; auto.
  - intros E. apply andb_false_elim in E. destruct E as [E | E]; [exact (A3 E) | exact (B3 E)].
Qed.

Lemma gamma_cvou_incl : forall dead sg a b v,
  wf_cvou a -> wf_cvou b -> cvou_incl a b = true ->
  gamma_cvou dead sg a v -> gamma_cvou dead sg b v.
Proof.
  intros dead sg a b v Wa Wb H (A1 & A2 & A3).
  unfold cvou_incl, CvalOffsetmapBridge.cvou_is_included,
    CvalOffsetmapBridge.flags_is_included in H.
  apply andb_prop in H. destruct H as [F C]. apply andb_prop in F. destruct F as [Fi Fe].
  split; [|split].
  - intros E. specialize (A1 E). rewrite A1 in Fi.
    destruct (v_init (cvou_flags b)); [discriminate Fi | reflexivity].
  - intros E. exact (gcc_incl sg _ _ v Wa Wb C (A2 E)).
  - intros E. apply A3. destruct (v_esc (cvou_flags a)); [|reflexivity].
    rewrite E in Fe. discriminate Fe.
Qed.

Lemma gamma_cvou_dead_mono : forall dead dead' sg x v,
  (forall b, In b dead' -> In b dead) ->
  gamma_cvou dead sg x v -> gamma_cvou dead' sg x v.
Proof.
  intros dead dead' sg x v H (A1 & A2 & A3). split; [|split]; auto.
  intros E b o Ev Hin. exact (A3 E b o Ev (H _ Hin)).
Qed.

Lemma gamma_cvou_bot : forall dead sg v, ~ gamma_cvou dead sg cvou_bot v.
Proof.
  intros dead sg v (H1 & H2 & _). cbn in H1, H2.
  destruct (Val.eq v Vundef) as [E | E]; [specialize (H1 E); discriminate H1|].
  specialize (H2 E). destruct (EvalExprs.gcc_gcv _ _ _ H2) as [c Hc].
  exact (CvalSpec.cv_bottom_sound c Hc).
Qed.

(** Reread of a loaded value at another signedness. *)
Definition reread (chunk : memory_chunk) (from to : bool) (cv : acv) : acv :=
  match chunk with
  | Mint64 => EvalExprs.rr 64 from to cv
  | Mfloat32 | Mfloat64 => cv
  | _ => EvalExprs.rr 32 from to cv
  end.

Lemma reread_wf : forall chunk f t cv, wfc cv -> wfc (reread chunk f t cv).
Proof. intros chunk f t cv W. destruct chunk; cbn [reread]; auto using EvalExprs.rr_wf. Qed.

Lemma reread_sound : forall chunk f t cv v,
  chunk_ok chunk = true ->
  Val.has_type v (type_of_chunk chunk) -> wfc cv ->
  gcc f cv v -> gcc t (reread chunk f t cv) v.
Proof.
  intros chunk f t cv v Ok Ht W G.
  destruct chunk; try discriminate Ok; cbn [reread];
    destruct v; cbn in Ht; try contradiction; try (exact G);
    try (unfold Archi.ptr64 in Ht; discriminate Ht);
    try (apply EvalExprs.rr32; assumption);
    try (apply EvalExprs.rr64; assumption);
    try (apply EvalExprs.rr_ptr; [assumption | lia | assumption]).
Qed.

Definition cvou_reread (chunk : memory_chunk) (from to : bool) (x : cvou) : cvou :=
  mk_cvou (cvou_flags x) (reread chunk from to (cvou_val x)).

Lemma cvou_reread_wf : forall chunk f t x, wf_cvou x -> wf_cvou (cvou_reread chunk f t x).
Proof. intros chunk f t x W. apply reread_wf. exact W. Qed.

Lemma gamma_cvou_reread : forall dead chunk f t x v,
  chunk_ok chunk = true ->
  Val.has_type v (type_of_chunk chunk) -> wf_cvou x ->
  gamma_cvou dead f x v -> gamma_cvou dead t (cvou_reread chunk f t x) v.
Proof.
  intros dead chunk f t x v Ok Ht W (H1 & H2 & H3). split; [|split]; cbn.
  - exact H1.
  - intros E. apply reread_sound; auto.
  - exact H3.
Qed.

(** ========================================================================= *)
(** Section 4: Concretization of slices, blocks and models                    *)
(** ========================================================================= *)

Definition gamma_slice (dead : list Z) (M : mem) (blk : block) (s : rich_slice) : Prop :=
  forall k v, 0 <= k < rs_count s ->
    Mem.load (rs_chunk s) M blk (rs_ofs s + k * size_chunk (rs_chunk s)) = Some v ->
    gamma_cvou dead (rs_sg s) (rs_val s) v.

Definition gamma_rom (dead : list Z) (M : mem) (blk : block) (m : rich_offsetmap) : Prop :=
  Forall (gamma_slice dead M blk) m.

(** The whole range [0, rb_size) of a described block is writable. *)
Definition gamma_block (dead : list Z) (M : mem) (b : Z) (rb : rich_block) : Prop :=
  Mem.range_perm M (Z.to_pos b) 0 (rb_size rb) Cur Writable /\
  gamma_rom dead M (Z.to_pos b) (rb_map rb).

Definition gamma_rm (st : rich_model) (M : mem) : Prop :=
  match st with
  | RMBottom => False
  | RMTop => True
  | RMMap nb bl dead =>
      Mem.nextblock M = nb /\
      forall b rb, bl_find b bl = Some rb ->
        0 < b /\ Plt (Z.to_pos b) nb /\ gamma_block dead M b rb
  end.

Definition wf_slice (s : rich_slice) : Prop :=
  chunk_ok (rs_chunk s) = true /\ wf_cvou (rs_val s).

Definition wf_rom (m : rich_offsetmap) : Prop := Forall wf_slice m.

Definition wf_rm (st : rich_model) : Prop :=
  match st with
  | RMMap _ bl _ => Forall (fun kx => wf_rom (rb_map (snd kx))) bl
  | _ => True
  end.

Lemma wf_rm_find : forall nb bl dead b rb,
  wf_rm (RMMap nb bl dead) -> bl_find b bl = Some rb -> wf_rom (rb_map rb).
Proof.
  intros nb bl dead b rb W H. cbn in W. rewrite Forall_forall in W.
  exact (W _ (bl_find_in _ _ _ H)).
Qed.

Lemma gamma_rm_top : forall M, gamma_rm RMTop M.
Proof. intros M. exact I. Qed.

Lemma gamma_slice_dead_mono : forall dead dead' M blk s,
  (forall b, In b dead' -> In b dead) ->
  gamma_slice dead M blk s -> gamma_slice dead' M blk s.
Proof.
  intros dead dead' M blk s H G k v Hk Hl.
  eapply gamma_cvou_dead_mono; [exact H | eapply G; eauto].
Qed.

(** A slice only depends on the loads of its own cells. *)
Lemma gamma_slice_ext : forall dead M M' blk s,
  (forall k v, 0 <= k < rs_count s ->
     Mem.load (rs_chunk s) M' blk (rs_ofs s + k * size_chunk (rs_chunk s)) = Some v ->
     Mem.load (rs_chunk s) M blk (rs_ofs s + k * size_chunk (rs_chunk s)) = Some v) ->
  gamma_slice dead M blk s -> gamma_slice dead M' blk s.
Proof. intros dead M M' blk s H G k v Hk Hl. eapply G; eauto. Qed.

(** ========================================================================= *)
(** Section 5: Static context: composites, variables, functions               *)
(** ========================================================================= *)

Definition comp_env : Type := composite_env.

Definition func_env : Type := list (ident * function).

Fixpoint fe_find (id : ident) (l : func_env) : option function :=
  match l with
  | [] => None
  | (k, f) :: r => if Pos.eqb k id then Some f else fe_find id r
  end.

Fixpoint vm_find (id : ident) (l : list (ident * Z)) : option Z :=
  match l with
  | [] => None
  | (k, b) :: r => if Pos.eqb k id then Some b else vm_find id r
  end.

(** [rc_lvars]: the addressable variables of the current frame (exact);
    [rc_gvars]: global variables; [rc_ret]: return type of the current
    function. *)
Record rctx : Type := mk_rctx {
  rc_cenv : comp_env;
  rc_gvars : list (ident * Z);
  rc_lvars : list (ident * Z);
  rc_funcs : func_env;
  rc_ret : type
}.

Definition rctx_ok (ge : genv) (rc : rctx) (e : env) : Prop :=
  rc_cenv rc = genv_cenv ge /\
  (forall id l ty, e ! id = Some (l, ty) -> vm_find id (rc_lvars rc) = Some (Z.pos l)) /\
  (forall id b, vm_find id (rc_lvars rc) = Some b ->
     exists l ty, e ! id = Some (l, ty) /\ b = Z.pos l) /\
  (forall id b l, vm_find id (rc_gvars rc) = Some b ->
     Genv.find_symbol ge id = Some l -> b = Z.pos l) /\
  (forall id f, fe_find id (rc_funcs rc) = Some f ->
     exists l, Genv.find_symbol ge id = Some l /\
               Genv.find_funct_ptr ge l = Some (Internal f)).

(** ========================================================================= *)
(** Section 6: Memval-level facts of upstream [Memdata]                       *)
(** ========================================================================= *)

Theorem encode_pointer_fragments : forall b o,
  encode_val Mptr (Vptr b o) =
  [Fragment (Vptr b o) Q64 7; Fragment (Vptr b o) Q64 6; Fragment (Vptr b o) Q64 5;
   Fragment (Vptr b o) Q64 4; Fragment (Vptr b o) Q64 3; Fragment (Vptr b o) Q64 2;
   Fragment (Vptr b o) Q64 1; Fragment (Vptr b o) Q64 0].
Proof. intros b o. reflexivity. Qed.

Theorem encode_float64_bytes : forall f,
  encode_val Mfloat64 (Vfloat f) =
  inj_bytes (encode_int 8 (Int64.unsigned (Floats.Float.to_bits f))).
Proof. intros f. reflexivity. Qed.

Theorem encode_float32_bytes : forall f,
  encode_val Mfloat32 (Vsingle f) =
  inj_bytes (encode_int 4 (Int.unsigned (Floats.Float32.to_bits f))).
Proof. intros f. reflexivity. Qed.

Theorem store_pointer_loadbytes_fragments : forall M b o b' o' M',
  Mem.store Mptr M b o (Vptr b' o') = Some M' ->
  Mem.loadbytes M' b o 8 = Some (encode_val Mptr (Vptr b' o')).
Proof.
  intros M b o b' o' M' H.
  pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ H) as L.
  exact L.
Qed.

Theorem store_pointer_load_same : forall M b o b' o' M',
  Mem.store Mptr M b o (Vptr b' o') = Some M' ->
  Mem.load Mptr M' b o = Some (Vptr b' o').
Proof.
  intros M b o b' o' M' H.
  pose proof (Mem.load_store_same _ _ _ _ _ _ H) as L. exact L.
Qed.

(** A pointer loaded from a cell that was just overwritten by a pointer
    store is that pointer, read through a pointer-compatible chunk: no
    partial or type-punned read forges a pointer. *)
Theorem store_pointer_load_pointer : forall M b o b' o' M' chunk vb vo,
  Mem.store Mptr M b o (Vptr b' o') = Some M' ->
  Mem.load chunk M' b o = Some (Vptr vb vo) ->
  Vptr b' o' = Vptr vb vo /\ Mem.compat_pointer_chunks Mptr chunk.
Proof.
  intros M b o b' o' M' chunk vb vo H L.
  destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ H L) as [(E & C & _) | D].
  - split; assumption.
  - exfalso. pose proof (size_chunk_pos chunk). pose proof (size_chunk_pos Mptr).
    destruct D as [D | [D | D]]; [congruence | lia | lia].
Qed.
