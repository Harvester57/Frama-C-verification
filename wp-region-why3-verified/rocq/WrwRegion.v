(** * WrwRegion: Frama-C Region analysis and WP memory models

    Frama-C 35.0~~dev (commit 438c6df4c2), [plugins/region/src] and
    [plugins/wp/src/{MemRegion,RegionAnalysis,MemVal,MemZeroAlias}.ml].

    - Section 1 (#283): the sub-object graph of regions ([included] /
      [separated], upstream wrong-direction depth pruning vs verified
      reachability).
    - Section 2 (#284, #285, #286, #287): the constraint generator of
      [code.ml] / [annot.ml] over [WrwPointsTo]: upstream drops
      [ERoundTrip] (integer-typed reads yield [None], [code.ml:73]),
      drops [SByteCopy] (arithmetic-typed assigns skip [add_points_to],
      [annot.ml:107]), and omits entry bindings (formals and global
      initializers).
    - Section 3 (#288): callee contracts [assigns c \from \nothing]
      ([annot.ml:55]).
    - Section 4 (#289): [MemVal.ml] ([-wp-model eva]) models covering
      all four upstream bugs: [separated] using conjunction instead of
      implication ([MemVal.ml:637]), inclusive range upper bound
      [a + n] instead of [a + n - 1] ([MemVal.ml:621]), [initialized]
      hardcoded to [p_true] ([MemVal.ml:641]), and [vset_from_validity]
      mapping [Base.Invalid] to [{0}] instead of [empty]
      ([MemVal.ml:540]), connected directly to [WrwWhy3Coll.vset].
    - Section 5 (#290, #291): Region node/range construction crashes
      ([guards.ml:58], [ranges.ml:34], [fields.ml]) and [MemZeroAlias]
      path resolution crash ([MemZeroAlias.ml:73]). *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import WrwWhy3Mem WrwWhy3Coll WrwPointsTo.
Import ListNotations.
Open Scope nat_scope.

Ltac splits := repeat match goal with |- _ /\ _ => split | |- _ <-> _ => split end.

(* ========================================================================= *)
(* Section 1: included / separated on the sub-object graph (#283)            *)
(* ========================================================================= *)

Record rgraph : Type := mkrgraph { parents : nat -> list nat; depth : nat -> nat }.

Definition rg_wf (g : rgraph) : Prop :=
  forall n p, In p (parents g n) -> depth g p < depth g n.

Inductive reach (g : rgraph) : nat -> nat -> Prop :=
  | reach_refl : forall n, reach g n n
  | reach_up : forall n p t, In p (parents g n) -> reach g p t -> reach g n t.

Fixpoint incl_search (prune : nat -> nat -> bool) (g : rgraph) (fuel : nat) (t n : nat) : bool :=
  match fuel with
  | O => false
  | S f =>
    if Nat.eqb n t then true
    else if prune (depth g n) (depth g t) then existsb (incl_search prune g f t) (parents g n)
    else false
  end.

(** Upstream: [if d <= depth then Queue.push src queue]. *)
Definition prune_upstream (d dt : nat) : bool := Nat.leb d dt.
(** Fixed: a node shallower than the target cannot reach it upwards. *)
Definition prune_fixed (d dt : nat) : bool := Nat.leb dt d.

Definition included_upstream (g : rgraph) (s t : nat) : bool :=
  incl_search prune_upstream g (S (depth g s)) t s.
Definition included_fixed (g : rgraph) (s t : nat) : bool :=
  incl_search prune_fixed g (S (depth g s)) t s.

Definition separated_r (incl : rgraph -> nat -> nat -> bool) (g : rgraph) (r1 r2 : nat) : bool :=
  negb (incl g r1 r2) && negb (incl g r2 r1).

Lemma reach_depth : forall g n t, rg_wf g -> reach g n t -> depth g t <= depth g n.
Proof.
  intros g n t Hw H. induction H as [m|m p u Hp Hr IH]; [lia|]. specialize (Hw m p Hp). lia.
Qed.

Lemma incl_fixed_sound : forall g fuel t n, incl_search prune_fixed g fuel t n = true -> reach g n t.
Proof.
  intros g fuel. induction fuel as [|f IH]; intros t n H.
  - discriminate.
  - cbn in H. destruct (Nat.eqb_spec n t) as [E|Hne]; [subst; apply reach_refl|].
    destruct (prune_fixed (depth g n) (depth g t)); [|discriminate].
    apply existsb_exists in H as [p [Hp Hs]]. eapply reach_up; [exact Hp | apply IH, Hs].
Qed.

Lemma incl_fixed_complete : forall g fuel t n, rg_wf g -> depth g n < fuel -> reach g n t ->
  incl_search prune_fixed g fuel t n = true.
Proof.
  intros g fuel. induction fuel as [|f IH]; intros t n Hw Hf Hr; [lia|]. cbn.
  destruct (Nat.eqb_spec n t) as [E|Hne]; [reflexivity|].
  inversion Hr as [|n' p t' Hp Hr']; subst; [congruence|].
  pose proof (reach_depth g n t Hw Hr). unfold prune_fixed. replace (Nat.leb (depth g t) (depth g n)) with true
    by (symmetry; apply Nat.leb_le; exact H).
  apply existsb_exists. exists p. split; [exact Hp|]. apply IH; try assumption.
  specialize (Hw n p Hp). lia.
Qed.

Theorem included_fixed_spec : forall g s t, rg_wf g -> (included_fixed g s t = true <-> reach g s t).
Proof.
  intros g s t Hw. unfold included_fixed. split; [apply incl_fixed_sound|].
  intros H. apply incl_fixed_complete; [exact Hw | lia | exact H].
Qed.

(** [separated] is sound: neither region is a sub-region of the other. *)
Theorem separated_fixed_sound : forall g r1 r2, rg_wf g ->
  separated_r included_fixed g r1 r2 = true -> ~ reach g r1 r2 /\ ~ reach g r2 r1.
Proof.
  intros g r1 r2 Hw H. unfold separated_r in H. apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H1, H2. split; intro R; apply (included_fixed_spec g _ _ Hw) in R; congruence.
Qed.

(** [struct S { int a; int b; } s;]: node 0 is [s] (depth 0), node 1 is
    [s.a] (field, parent 0, depth 1). *)
Definition g_field : rgraph :=
  mkrgraph (fun n => if Nat.eqb n 1 then [0] else []) (fun n => if Nat.eqb n 1 then 1 else 0).

Lemma g_field_wf : rg_wf g_field.
Proof.
  intros n p Hp. unfold g_field in *. cbn in *.
  destruct (Nat.eqb_spec n 1) as [->|_]; cbn in Hp; [destruct Hp as [<-|[]]; cbn; lia | contradiction].
Qed.

Lemma g_field_reach : reach g_field 1 0.
Proof. eapply reach_up; [cbn; left; reflexivity | apply reach_refl]. Qed.

(** Upstream: [&s.a] and [&s] are reported separated although [s.a] is a
    sub-object of [s]. *)
Lemma separated_upstream_g_field : separated_r included_upstream g_field 1 0 = true.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: the constraint generator (#284, #285, #286, #287)              *)
(* ========================================================================= *)

(** Upstream [code.ml:73]: the value of an integer-typed expression is
    [None]; a cast to a pointer of such a value creates a fresh node
    (no constraint). *)
Definition enode_upstream (s : sol) (e : pexp) : option node :=
  match e with
  | EAddr c => Some (rg s c)
  | ERead c => Some (pt s (rg s c))
  | EDeref c => Some (pt s (pt s (rg s c)))
  | ERoundTrip _ => None
  | EInt _ => None
  end.

(** Upstream Region constraints: integer round trips yield [None]
    ([code.ml:73]) and byte-wise arithmetic copies emit no points-to
    constraint ([annot.ml:107]). Struct copies ([SCopy]) are kept. *)
Definition sat_stmt_upstream (s : sol) (t : stmt) : Prop :=
  match t with
  | SAssign c e => oeq (pt s (rg s c)) (enode_upstream s e)
  | SStore c e => oeq (pt s (pt s (rg s c))) (enode_upstream s e)
  | SCopy dst src => sat_copy s dst src
  | SByteCopy _ _ => True
  end.

Definition sat_upstream (s : sol) (p : list stmt) : Prop := Forall (sat_stmt_upstream s) p.

(** Executable filter corresponding to [sat_upstream]: drops round-trip
    assignments/stores and byte-wise copies. *)
Fixpoint drop_region_upstream (p : list stmt) : list stmt :=
  match p with
  | [] => []
  | SByteCopy _ _ :: tl => drop_region_upstream tl
  | SAssign _ (ERoundTrip _) :: tl => drop_region_upstream tl
  | SStore _ (ERoundTrip _) :: tl => drop_region_upstream tl
  | t :: tl => t :: drop_region_upstream tl
  end.

(** Region constraints for a program with entry bindings (formals or
    global initializers): upstream ignores the entry bindings, the
    verified generator includes them. *)
Definition init_stmts (inits : list (cell * pexp)) : list stmt :=
  map (fun ce => SAssign (fst ce) (snd ce)) inits.

Definition region_sat_upstream (s : sol) (inits : list (cell * pexp)) (body : list stmt) : Prop :=
  sat_upstream s body.
Definition region_sat_fixed (s : sol) (inits : list (cell * pexp)) (body : list stmt) : Prop :=
  sat s (init_stmts inits ++ body).

(** The verified generator: from the entry bindings, every run keeps the
    invariant, so separated pointee regions are disjoint cells. *)
Theorem region_fixed_sound : forall s inits body p q a b,
  region_sat_fixed s inits body ->
  let st := exec (init_state inits) body in
  st p = VPtr a -> st q = VPtr b -> pt s (rg s p) <> pt s (rg s q) -> a <> b.
Proof.
  intros s inits body p q a b Hs st Ha Hb Hn.
  unfold region_sat_fixed, sat in Hs. apply Forall_app in Hs as [Hi Hb'].
  apply (separation_sound s body (init_state inits) p q a b Hb'); try assumption.
  apply init_sound, Hi.
Qed.

(** A cell [x] and the target of a pointer [p] in different regions are
    different cells (the form [x == 1 after *p = 2] takes in WP). *)
Theorem region_fixed_sound_cell : forall s inits body p x a,
  region_sat_fixed s inits body ->
  exec (init_state inits) body p = VPtr a -> pt s (rg s p) <> rg s x -> a <> x.
Proof.
  intros s inits body p x a Hs Ha Hn E. subst a.
  unfold region_sat_fixed, sat in Hs. apply Forall_app in Hs as [Hi Hb].
  pose proof (exec_sound s body _ Hb (init_sound s inits Hi)) as H. apply Hn, (H p x Ha).
Qed.

(* ========================================================================= *)
(* Section 3: \from \nothing callee contracts (#288)                         *)
(* ========================================================================= *)

(** A callee contract [assigns c \from \nothing] ([annot.ml:55]) may be
    implemented by [c = &d] for any address-taken cell [d]. *)
Definition contract_spec (abs : cell -> list cell -> list stmt) : Prop :=
  forall s c taken d, sat s (abs c taken) -> In d taken -> sat s [SAssign c (EAddr d)].

Definition abs_upstream (c : cell) (taken : list cell) : list stmt := [].
Definition abs_fixed (c : cell) (taken : list cell) : list stmt := map (fun d => SAssign c (EAddr d)) taken.

Theorem contract_fixed_sound : contract_spec abs_fixed.
Proof.
  intros s c taken d Hs Hd. unfold sat, abs_fixed in *. rewrite Forall_forall in Hs.
  constructor; [|constructor]. apply Hs. apply in_map_iff. exists d. split; [reflexivity | exact Hd].
Qed.

(* ========================================================================= *)
(* Section 4: MemVal.ml (-wp-model eva) models (#289)                        *)
(* ========================================================================= *)

Open Scope Z_scope.

(** 4a. [MemVal.ml:637]: [separated] uses [F.p_and] instead of [F.p_imply],
    returning [false] whenever [base p <> base q]. *)
Definition sep_memval_upstream (p : addr) (lp : Z) (q : addr) (lq : Z) : bool :=
  Z.eqb (base p) (base q) && ((offset q + lq <=? offset p) || (offset p + lp <=? offset q)).

(** 4b. [MemVal.ml:621]: [range_to_base_offset] builds the closed range
    [[a, a + n]] instead of [[a, a + n - 1]], so adjacent segments
    [[0, 4)] and [[4, 8)] share byte [4]. *)
Definition memval_range_upstream (a n : Z) : vset := VRange a (a + n).
Definition memval_range_fixed (a n : Z) : vset := VRange a (a + n - 1).

Definition sep_memval_range_upstream (p : addr) (lp : Z) (q : addr) (lq : Z) : bool :=
  (lp <=? 0) || (lq <=? 0) || negb (Z.eqb (base p) (base q))
  || (offset q + lq <? offset p) || (offset p + lp <? offset q).

Theorem memval_range_fixed_disjoint_iff : forall p lp q lq,
  lp > 0 -> lq > 0 -> base p = base q ->
  (vdisjoint (memval_range_fixed (offset p) lp) (memval_range_fixed (offset q) lq) <->
   separated p lp q lq).
Proof.
  intros p lp q lq Hlp Hlq Hb. unfold memval_range_fixed, separated.
  rewrite vset_range_disjoint_iff by lia. lia.
Qed.

(** 4c. [MemVal.ml:641]: [let initialized _sigma _l = F.p_true (* todo *)]. *)
Definition memval_init_upstream (_ : list (Z * Z)) (_ : addr) : bool := true.
Definition memval_init_fixed (inited : list (Z * Z)) (p : addr) : bool :=
  existsb (fun bo => Z.eqb (fst bo) (base p) && Z.eqb (snd bo) (offset p)) inited.

Definition init_memval_spec (f : list (Z * Z) -> addr -> bool) : Prop :=
  forall inited p, f inited p = true <-> In (base p, offset p) inited.

Theorem memval_init_fixed_spec : init_memval_spec memval_init_fixed.
Proof.
  intros inited [b o]. unfold memval_init_fixed. rewrite existsb_exists. split.
  - intros [[b' o'] [Hin E]]. cbn in *. rewrite andb_true_iff, !Z.eqb_eq in E.
    destruct E as [-> ->]. exact Hin.
  - intros Hin. exists (b, o). split; [exact Hin | cbn; rewrite !Z.eqb_refl; reflexivity].
Qed.

(** 4d. [MemVal.ml:540]: [vset_from_validity] maps [Base.Invalid] (used
    for [Base.null]) to [Vset.singleton 0] instead of [Vset.empty], making
    [\valid_read((char* )0)] provable. *)
Inductive base_validity : Type :=
  | BEmpty
  | BInvalid
  | BKnown (lo hi : Z).

Definition vset_of_validity_upstream (v : base_validity) : vset :=
  match v with
  | BEmpty => VEmpty
  | BInvalid => VSingle 0
  | BKnown lo hi => VRange lo hi
  end.

Definition vset_of_validity_fixed (v : base_validity) : vset :=
  match v with
  | BEmpty => VEmpty
  | BInvalid => VEmpty
  | BKnown lo hi => VRange lo hi
  end.

Definition valid_base_offset (vs_of : base_validity -> vset) (v : base_validity) (ofs len : Z) : bool :=
  if len <=? 0 then true
  else match vs_of v with
       | VEmpty => false
       | VSingle x => Z.eqb ofs x && Z.eqb len 1
       | VRange lo hi => (lo <=? ofs) && (ofs + len - 1 <=? hi)
       | VRangeSup hi => ofs + len - 1 <=? hi
       | VRangeInf lo => lo <=? ofs
       | VAll => true
       | _ => false
       end.

Definition valid_base_spec (f : base_validity -> Z -> Z -> bool) : Prop :=
  forall v ofs len, len > 0 ->
    (f v ofs len = true <-> vsubset (memval_range_fixed ofs len) (vset_of_validity_fixed v)).

Theorem memval_valid_base_fixed_spec : valid_base_spec (valid_base_offset vset_of_validity_fixed).
Proof.
  intros v ofs len Hlen. unfold valid_base_offset, vsubset, memval_range_fixed.
  destruct (Z.leb_spec len 0); [lia|].
  destruct v as [| |lo hi]; cbn [vset_of_validity_fixed].
  - split; [discriminate|]. intros Hsub. specialize (Hsub ofs).
    rewrite vset_range_closed in Hsub. specialize (Hsub ltac:(lia)). discriminate.
  - split; [discriminate|]. intros Hsub. specialize (Hsub ofs).
    rewrite vset_range_closed in Hsub. specialize (Hsub ltac:(lia)). discriminate.
  - rewrite andb_true_iff, !Z.leb_le. split.
    + intros [Hlo Hhi] x Hx. rewrite vset_range_closed in *. lia.
    + intros Hsub.
      pose proof (Hsub ofs (proj2 (vset_range_closed ofs ofs (ofs + len - 1)) ltac:(lia))) as H1.
      pose proof (Hsub (ofs + len - 1) (proj2 (vset_range_closed (ofs + len - 1) ofs (ofs + len - 1)) ltac:(lia))) as H2.
      rewrite vset_range_closed in H1, H2. lia.
Qed.

(* ========================================================================= *)
(* Section 5: Region and ZeroAlias crash models (#290, #291)                 *)
(* ========================================================================= *)

(** Region node construction for the inputs of the three crash reproducers
    (#290): [None] models an uncaught exception ([Option.get None],
    [Invalid_argument "Region.Ranges.singleton"], [SizeOfError]). *)
Inductive rinput : Type :=
  | RIntToPtr                 (** [*(int* )0x4000 = 1] under [-region] *)
  | RField (off len : Z)      (** field byte range; flexible array member has [len = 0] *)
  | RIncompleteArray          (** [extern int t[];] *)
  | RPlain (off len : Z).     (** well-sized field/object *)

Inductive rlayout : Type :=
  | RLRange (lo hi : Z)       (** bounded closed byte range [[lo, hi]] *)
  | RLUnbounded               (** unknown/flexible upper bound *)
  | RLUnknownPtr.             (** pointer cast from raw integer address *)

Definition region_node_upstream (i : rinput) : option rlayout :=
  match i with
  | RIntToPtr => None
  | RField off len => if len <=? 0 then None else Some (RLRange off (off + len - 1))
  | RIncompleteArray => None
  | RPlain off len => if len <=? 0 then Some RLUnbounded else Some (RLRange off (off + len - 1))
  end.

Definition region_node_fixed (i : rinput) : option rlayout :=
  match i with
  | RIntToPtr => Some RLUnknownPtr
  | RField off len => if len <=? 0 then Some RLUnbounded else Some (RLRange off (off + len - 1))
  | RIncompleteArray => Some RLUnbounded
  | RPlain off len => if len <=? 0 then Some RLUnbounded else Some (RLRange off (off + len - 1))
  end.

Definition total_region_spec (f : rinput -> option rlayout) : Prop :=
  (forall i, f i <> None) /\
  (forall off len, len > 0 -> f (RField off len) = Some (RLRange off (off + len - 1))).

Theorem region_node_fixed_spec : total_region_spec region_node_fixed.
Proof.
  split.
  - intros [| off len | | off len]; cbn; try discriminate; destruct (len <=? 0); discriminate.
  - intros off len Hlen. cbn. destruct (Z.leb_spec len 0); [lia | reflexivity].
Qed.

(** ZeroAlias region paths (#291, [MemZeroAlias.ml:73]): [S] (dereference)
    and [I] (index). [p[0]] is [*(p + 0)], path [[S; I]] on an [int]
    pointee. *)
Inductive rstep : Type := RS | RI.
Inductive robj : Type := OInt | OArray (elt : robj) | OPtr (pointee : robj).

Fixpoint obj_of_path_upstream (o : robj) (path : list rstep) : option robj :=
  match path with
  | [] => Some o
  | RS :: tl => match o with OPtr t => obj_of_path_upstream t tl | _ => None end
  | RI :: tl => match o with OArray t => obj_of_path_upstream t tl | _ => None end
  end.

(** Fixed: an index step on a non-array is pointer arithmetic on the
    current object. *)
Fixpoint obj_of_path_fixed (o : robj) (path : list rstep) : option robj :=
  match path with
  | [] => Some o
  | RS :: tl => match o with OPtr t => obj_of_path_fixed t tl | _ => None end
  | RI :: tl => match o with OArray t => obj_of_path_fixed t tl | _ => obj_of_path_fixed o tl end
  end.

(** Well-typed paths: every [S] step is applied to a pointer. *)
Fixpoint well_typed (o : robj) (path : list rstep) : Prop :=
  match path with
  | [] => True
  | RS :: tl => match o with OPtr t => well_typed t tl | _ => False end
  | RI :: tl => match o with OArray t => well_typed t tl | _ => well_typed o tl end
  end.

Definition zpath_spec (f : robj -> list rstep -> option robj) : Prop :=
  forall o path, well_typed o path -> f o path <> None.

Theorem obj_of_path_fixed_spec : zpath_spec obj_of_path_fixed.
Proof.
  intros o path. revert o. induction path as [|[] tl IH]; intros o H; cbn in *; [discriminate| |].
  - destruct o; try contradiction. apply IH, H.
  - destruct o; apply IH; exact H.
Qed.
