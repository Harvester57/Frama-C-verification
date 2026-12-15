(** Values for the positive-witness search of model-verified (alignment plan, Phase 5, step 3).

    The values are those the stage's differential harness builds, model-verified/diff/diff_probe.ml,
    and its C99 oracle, model-verified/diff/c99_model_oracle.c, cut down to the bases 0, 1 and 2 so
    that the search stays small:
    - environments: [NegativeWitnesses.wenv] (NegativeWitnesses.v:90): base 0 is NULL and base 1
      the one-byte global g8 of build_universe (diff_probe.ml:539-556), base 2 a second one-byte
      global, every other base invalid as default_bi (diff_probe.ml:515); and the same environment
      in which base 1 is an allocated base (the heap bases of build_universe,
      diff_probe.ml:551-552, at one byte), for the statement on [Mem.free];
    - abstract states: MTop and MBottom (api_m_top, api_m_bottom, diff_probe.ml:2788-2789), the
      empty map (api_m_empty, diff_probe.ml:2791), and [NegativeWitnesses.w_state]
      (NegativeWitnesses.v:271), the exact state (exact_state, diff_probe.ml:2682) of a concrete
      state whose bases 1 and 2 hold the byte 1;
    - concrete states: [NegativeWitnesses.w_cs] (NegativeWitnesses.v:276), every base live and
      holding the byte 1 (gen_cstate, diff_probe.ml:2670); [NegativeWitnesses.p_cs]
      (NegativeWitnesses.v:576), every bit uninitialized (cs_empty and cs_set_default,
      diff_probe.ml:2790, 2691); then the concrete states read off the CompCert memories below;
    - locations: loc1 1 0 8 (diff_probe.ml:1154), the same address with size STop (rand_size,
      diff_probe.ml:1145) and [NegativeWitnesses.w_loc]; addresses and zones: base 1 at the
      singleton 0 (ival_single, diff_probe.ml:1153), ABTop and ZTop (BSTop, 0) and the empty maps
      (rand_addr, diff_probe.ml:1136, 1138; rand_zone, diff_probe.ml:1109-1110), bits 0..7 of base 1
      (rand_itvs, diff_probe.ml:1096-1101); extended locations: the singleton as an interval and
      the top address (rand_ext_ival, rand_addr_ext, diff_probe.ml:1709-1723); the access kinds of
      rand_ak (diff_probe.ml:1151);
    - Lmap_bitwise: the boolean lattices [bool_lat_ops dib] of LmbSuite (diff_probe.ml:1982-1985)
      for both values of dib, the state [NegativeWitnesses.lb_state] (NegativeWitnesses.v:892),
      Top, Bottom and the empty map (rand_state, diff_probe.ml:2065), bitwise offsetmaps of one
      interval (wf_bo_ref, diff_probe.ml:1958);
    - CompCert memories: one block of one byte, an object of the oracle (the B line,
      c99_model_oracle.c:20; heap_new, :272), fresh (every byte undefined), then after a store of
      the byte 1 (store_bytes, c99_model_oracle.c:306), after a storebytes of the encoding of 1 and
      of an undefined byte (the memcpy of uninitialized bytes, c99_model_oracle.c:22, 53), and the
      empty memory after a free of an empty range (op_free, c99_model_oracle.c:280).
    Where the harness has no value of a type, the values are the simplest the stage's own sources
    build, each cited: a block holding a pointer fragment (the oracle stores no pointer), and the
    parameters of the generic LmapParam statements (constant functions, the identity, boolean
    operators, the stage's [bool_vle], LmapBitwise.v:1835).

    The file has four parts. Part A is data. Part B registers lemmas of the stage. Part C proves
    lemmas of this file over values that compute, and the tactics of its hints. Part D proves the
    lemmas over CompCert memories, each followed by its own hint line, so that one that does not
    compile can be deleted with its hint line without touching the rest. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Maps Integers.
From compcert.common Require Import AST Values Memdata Memtype Memory.
From compcert.x86_64 Require Archi.
From FvalVerified Require FvalFloat.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset IntIntervalsExt VOrUninit OffsetmapSpec OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapBitwise LmapParam.
From ModelVerified Require
  MemoryZone LocationsSpec LocationsExt LmapModel ModelCompCertBridge NegativeWitnesses.
From SpecGrid Require Import SpecSat IvalPool FvalPool OffsetmapPool CvaluePool.
Import ListNotations.
Open Scope Z_scope.

(** * Part A: values *)

(** The stage's type abbreviations, unfolded by instance resolution. *)
#[export] Typeclasses Transparent
  ModelTypes.base_id ModelTypes.base_set ModelTypes.origin ModelTypes.addr_bytes
  ModelTypes.model_env ModelTypes.bit_offsetmap.

(** Integers: base 1 (g8, diff_probe.ml:549; the base of loc1, :1154), the offset 0 (ival_single 0,
    :1153), the size 8 (loc1's size; rand_size, :1148) and base 2. Declared after the integers of
    IvalPool, FvalPool and CvaluePool at the same priority: tried before them. *)
#[export] Instance mdl_pool_Z : Pool Z := {| pool := [1; 0; 8; 2] |}.

(** The value type of Lmap_bitwise and of the parametric Lmap: [bool], the type the harness runs
    LmbSuite with ([bool M.bit_offsetmap], diff_probe.ml:1958, 1985). *)
#[export] Instance mdl_pool_type : Pool Type := {| pool := [(bool : Type)] |}.

(** ** Environments *)

(** [NegativeWitnesses.wenv] with base 1 allocated (the heap bases of build_universe,
    diff_probe.ml:551-552, at one byte, with the validity of g8). *)
Definition mdl_aenv : model_env :=
  fun b => if Z.eqb b 1 then mk_base_info BKAllocated (VKnown 0 7) false
           else NegativeWitnesses.wenv b.

(** [NegativeWitnesses.wenv] with base 1 given 8 bytes (bits 0..63), for the 16/32/64-bit
    CompCert load/store bridge statements. *)
Definition mdl_wenv8 : model_env :=
  fun b => if Z.eqb b 1 then mk_base_info BKGlobal (VKnown 0 63) false
           else NegativeWitnesses.wenv b.

Definition mdl_envs : list model_env := [NegativeWitnesses.wenv; mdl_wenv8; mdl_aenv].
#[export] Instance mdl_pool_env : Pool model_env := {| pool := mdl_envs |}.
#[export] Instance mdl_pool_env_fun : Pool (Z -> base_info) := {| pool := mdl_envs |}.

(** ** Offsetmaps, bit memories, abstract states *)

(** The offsetmap of the byte 1 (NegativeWitnesses.v:118; the offsetmap om_of_bits builds for a
    byte holding 1, exact_state, diff_probe.ml:2687), the top byte, and the empty offsetmap. *)
Definition mdl_om8_1 : offsetmap := NegativeWitnesses.om_val 1.
#[export] Instance mdl_pool_om : Pool offsetmap :=
  {| pool := [mdl_om8_1; om_create 8 vou_top 8; []] |}.

(** Bit memories: the byte 1 at every offset (NegativeWitnesses.v:127, the memory of w_cs), all
    zero, all uninitialized (cs_set_default, diff_probe.ml:2694). *)
Definition mdl_bits1 : BitVal.mem := NegativeWitnesses.mem_of 1.
Definition mdl_words : list BitVal.cword := [mdl_bits1; cword_zero; (fun _ : Z => CB_uninit)].
#[export] Instance mdl_pool_bitmem : Pool BitVal.mem := {| pool := mdl_words |}.
#[export] Instance mdl_pool_cword : Pool BitVal.cword := {| pool := mdl_words |}.

(** api_m_top (diff_probe.ml:2789), the exact state w_state, api_m_empty (:2791), api_m_bottom
    (:2788). *)
#[export] Instance mdl_pool_model : Pool model :=
  {| pool := [MTop; NegativeWitnesses.w_state; MMap []; MBottom] |}.

(** Binding lists of [MMap]: empty, and the bindings of w_state (NegativeWitnesses.v:271). *)
#[export] Instance mdl_pool_bindings : Pool (list (base_id * offsetmap)) :=
  {| pool := [[]; [(1, mdl_om8_1); (2, mdl_om8_1)]] |}.

(** ** Locations, addresses, zones *)

Definition mdl_loc8 : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue 8).
Definition mdl_loc16 : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue 16).
Definition mdl_loc32 : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue 32).
Definition mdl_loc64 : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue 64).
Definition mdl_loc_top : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) STop.

(** loc1 1 0 8 (diff_probe.ml:1154), the same with size STop (:1145), 16/32/64-bit sizes for the
    CompCert multi-byte bridge statements, and w_loc (NegativeWitnesses.v:273). *)
#[export] Instance mdl_pool_loc : Pool location :=
  {| pool := [mdl_loc8; mdl_loc_top; mdl_loc16; mdl_loc32; mdl_loc64; NegativeWitnesses.w_loc] |}.

(** rand_addr (diff_probe.ml:1139-1141 with ival_single 0; 1136; 1138). *)
#[export] Instance mdl_pool_addr : Pool addr_bits :=
  {| pool := [ABMap [(1, ival_in_singleton 0)]; ABTop CvalTypes.BSTop 0; ABMap []] |}.

(** rand_zone (diff_probe.ml:1111-1113 with bits 0..7; 1109; 1110). *)
#[export] Instance mdl_pool_zone : Pool zone :=
  {| pool := [ModelTypes.ZMap [(1, IItvList [(0, 7)])]; ZTop CvalTypes.BSTop 0;
              ModelTypes.ZMap []] |}.

(** rand_ak (diff_probe.ml:1151). *)
#[export] Instance mdl_pool_ak : Pool access_kind :=
  {| pool := [AKRead; AKWrite; AKObjectPointer; AKAnyPointer] |}.

(** rand_addr_ext with the singleton 0 as an interval, and the top address (diff_probe.ml:1709-1723). *)
Definition mdl_locx8 : LocationsExt.location_ext :=
  LocationsExt.mk_loc_ext (LocationsExt.ABExtMap [(1, IExtItv (Some 0) (Some 0) 0 1)]) (SValue 8).
#[export] Instance mdl_pool_locx : Pool LocationsExt.location_ext :=
  {| pool := [mdl_locx8; LocationsExt.mk_loc_ext (LocationsExt.ABExtTop CvalTypes.BSTop 0) STop] |}.

(** ** Lmap_bitwise and the parametric Lmap over [bool] *)

(** api_bool_lat_ops dib of LmbSuite (diff_probe.ml:1985), both values of dib. *)
#[export] Instance mdl_pool_lat_ops : Pool (lat_ops bool) :=
  {| pool := [bool_lat_ops true; bool_lat_ops false] |}.

(** The order of the boolean lattice (LmapBitwise.v:1835), then the full relation (the harness has
    no relation; every [lat_laws] law holds for it, see [mdl_lat_laws_true]). *)
#[export] Instance mdl_pool_vle : Pool (bool -> bool -> Prop) :=
  {| pool := [bool_vle; (fun _ _ : bool => True)] |}.

(** Top, lb_state (NegativeWitnesses.v:892), the empty map, Bottom (rand_state, diff_probe.ml:2065). *)
#[export] Instance mdl_pool_lmb : Pool (lmap_bitwise bool) :=
  {| pool := [LMBTop; NegativeWitnesses.lb_state; LMBMap []; LMBBottom] |}.

(** One interval of 8 bits (wf_bo_ref, diff_probe.ml:1958; bo_create, LmapBitwise.v:155), empty. *)
#[export] Instance mdl_pool_bo : Pool (bit_offsetmap bool) :=
  {| pool := [bo_create 8 true; bo_create 8 false; []] |}.

(** Concretizations [base_id -> Z -> bool]: the harness has none; the two constants. *)
#[export] Instance mdl_pool_bitfun : Pool (base_id -> Z -> bool) :=
  {| pool := [(fun (_ : base_id) (_ : Z) => false); (fun (_ : base_id) (_ : Z) => true)] |}.
#[export] Instance mdl_pool_zzfun : Pool (Z -> Z -> bool) :=
  {| pool := [(fun (_ : base_id) (_ : Z) => false); (fun (_ : base_id) (_ : Z) => true)] |}.

(** Functions over the value type of LmapParam.v: the harness has none. *)
#[export] Instance mdl_pool_bb : Pool (bool -> bool) :=
  {| pool := [(fun x : bool => x); (fun _ : bool => false); negb] |}.
#[export] Instance mdl_pool_bbb : Pool (bool -> bool -> bool) :=
  {| pool := [(fun _ _ : bool => false); orb; Bool.eqb] |}.
#[export] Instance mdl_pool_bob : Pool (bool -> option bool) :=
  {| pool := [(fun x : bool => Some x); (fun _ : bool => None)] |}.
#[export] Instance mdl_pool_bbob : Pool (bool -> bool -> option bool) :=
  {| pool := [(fun (a _ : bool) => Some a); (fun _ _ : bool => None)] |}.

(** [BitVal.or_bottom] (BitVal.v:8; the or_bottom of IvalPool and FvalPool is another type). *)
#[export] Instance mdl_pool_or_bottom (A : Type) {HA : Pool A} : Pool (BitVal.or_bottom A) :=
  {| pool := map BitVal.Value (pool A) ++ [BitVal.Bottom] |}.
#[export] Instance mdl_pool_bobot : Pool (bool -> BitVal.or_bottom bool) :=
  {| pool := [(fun x : bool => BitVal.Value x); (fun _ : bool => BitVal.Bottom)] |}.
#[export] Instance mdl_pool_bbobot : Pool (bool -> bool -> BitVal.or_bottom bool) :=
  {| pool := [(fun (_ x : bool) => BitVal.Value x); (fun _ _ : bool => BitVal.Bottom)] |}.

(** The constructors of LmapParam.v:32-51. *)
#[export] Instance mdl_pool_lmstate : Pool (lmap_state bool) :=
  {| pool := [LMTop; LMMap true; LMBottom] |}.
#[export] Instance mdl_pool_dc : Pool (default_contents bool) :=
  {| pool := [DCOther; DCTop true; DCConstant true; DCBottom] |}.

(** ** CompCert values and memories *)

(** The one-byte store of the oracle (store_bytes with n = 1, c99_model_oracle.c:306): only
    [Mint8unsigned] stores into the one-byte block; [Mbool] and [Mint8signed] follow. *)
#[export] Instance mdl_pool_chunk : Pool memory_chunk :=
  {| pool := [Mint8unsigned; Mbool; Mint8signed] |}.

(** The byte 1 the store writes, then 0; and 64-bit 0 first for the 8-byte store/load bridge. *)
#[export] Instance mdl_pool_int : Pool Int.int := {| pool := [Int.repr 1; Int.repr 0] |}.
#[export] Instance mdl_pool_int64 : Pool Int64.int := {| pool := [Int64.repr 0; Int64.repr 1] |}.

(** One undefined byte (a fresh object, c99_model_oracle.c:41), the byte 1, a pointer fragment
    (Memdata.memval; the oracle stores no pointer), nothing. *)
#[export] Instance mdl_pool_memvals : Pool (list memval) :=
  {| pool := [[Undef]; [Byte (Byte.repr 1)]; [Fragment Vundef Q32 0%nat]; []] |}.

(** Block 1 of one byte, fresh ([Mem.alloc], as compcert_alloc_m_add_base_sound,
    ModelCompCertBridge.v:318). The others write into it at offset 0: the byte 1 by a store, the
    encoding of 1 and an undefined byte by a storebytes, and a pointer fragment. [mdl_cc_mfree0]:
    the empty memory after a free of the empty range [1, 1) of block 1. A write that the lemmas of
    Part D do not prove possible leaves the memory unchanged. *)
Definition mdl_cc_m1 : Mem.mem := fst (Mem.alloc Mem.empty 0 1).

Definition mdl_cc_m2s : Mem.mem :=
  match Mem.store Mint8unsigned mdl_cc_m1 1%positive 0 (Vint (Int.repr 1)) with
  | Some m => m
  | None => mdl_cc_m1
  end.

Definition mdl_cc_m2b : Mem.mem :=
  match Mem.storebytes mdl_cc_m1 1%positive 0 (inj_bytes (encode_int_le true 1%nat 1)) with
  | Some m => m
  | None => mdl_cc_m1
  end.

Definition mdl_cc_m1u : Mem.mem :=
  match Mem.storebytes mdl_cc_m1 1%positive 0 [Undef] with
  | Some m => m
  | None => mdl_cc_m1
  end.

Definition mdl_cc_mfrag : Mem.mem :=
  match Mem.storebytes mdl_cc_m1 1%positive 0 [Fragment Vundef Q32 0%nat] with
  | Some m => m
  | None => mdl_cc_m1
  end.

Definition mdl_cc_mfree0 : Mem.mem := Mem.unchecked_free Mem.empty 1%positive 1 1.

(** Block 1 of 8 bytes, fresh and after storing a 64-bit 0 at offset 0, for the 16/32/64-bit
    CompCert bridge statements. *)
Definition mdl_cc_m8 : Mem.mem := fst (Mem.alloc Mem.empty 0 8).
Definition mdl_cc_m8s : Mem.mem :=
  match Mem.store Mint64 mdl_cc_m8 1%positive 0 (Vlong (Int64.repr 0)) with
  | Some m => m
  | None => mdl_cc_m8
  end.

(** One list for [Mem.mem] and [Mem.mem'], the inputs first. *)
Definition mdl_mems : list Mem.mem :=
  [Mem.empty; mdl_cc_m1; mdl_cc_m2s; mdl_cc_m1u; mdl_cc_m2b; mdl_cc_mfrag; mdl_cc_mfree0;
   mdl_cc_m8; mdl_cc_m8s].
#[export] Instance mdl_pool_cc_mem : Pool Mem.mem := {| pool := mdl_mems |}.
#[export] Instance mdl_pool_cc_mem_prime : Pool Mem.mem' := {| pool := mdl_mems |}.

(** The concrete state a CompCert memory gives (base b is block [Z.to_pos b], read little-endian,
    ModelCompCertBridge.v:57-60), with the given live bases. [mdl_cs_m0]: no live base, as the
    empty memory. [mdl_live1]: base 1 live after its allocation ([cs_alloc],
    ModelCompCertBridge.v:304). *)
Definition mdl_cs_of (live : base_id -> bool) (M : Mem.mem) : cstate :=
  mk_cstate live (fun b => mem_of_contents true (PMap.get (Z.to_pos b) (Mem.mem_contents M))).
Definition mdl_cs_m0 : cstate := mdl_cs_of (fun _ => false) Mem.empty.
Definition mdl_live1 : base_id -> bool := cs_live (ModelCompCertBridge.cs_alloc true mdl_cs_m0 1).
Definition mdl_cs_m1 : cstate := mdl_cs_of mdl_live1 mdl_cc_m1.
Definition mdl_cs_m2 : cstate := mdl_cs_of mdl_live1 mdl_cc_m2s.
Definition mdl_cs_mfrag : cstate := mdl_cs_of mdl_live1 mdl_cc_mfrag.
Definition mdl_cs_m8 : cstate := mdl_cs_of mdl_live1 mdl_cc_m8.
Definition mdl_cs_m8s : cstate := mdl_cs_of mdl_live1 mdl_cc_m8s.

(** w_cs and p_cs first (the states the other statements read), then those of the memories. *)
#[export] Instance mdl_pool_cstate : Pool cstate :=
  {| pool := [NegativeWitnesses.w_cs; NegativeWitnesses.p_cs; mdl_cs_m0; mdl_cs_m1; mdl_cs_m2;
              mdl_cs_mfrag; mdl_cs_m8; mdl_cs_m8s] |}.

(** [Mem.store], [Mem.storebytes], [Mem.load], [Mem.loadbytes], [Mem.free] and the permission
    tests do not reduce under [vm_compute]: a premise that holds one, a memory written by one, a
    concrete state read off such a memory, or the CompCert correspondence predicates (which unfold
    to such terms) is closed by the lemmas of Part D, never by computation. This redefinition
    replaces that of CvaluePool.v, whose cases it keeps.

    A goal that quantifies over a variable its body depends on ([forall b : Z, ... b ...]) is not
    computed either: [vm_compute] normalizes under the binder, where the definitions over [b] do not
    reduce, and the search ran out of memory on one ([m_filter_base_sound]). [sat_prove] introduces
    the variable and takes such a goal apart instead. *)
Ltac mdl_computable_term t :=
  lazymatch t with
  | context [FvalFloat.flt_of_Z] => fail
  | context [Mem.store] => fail
  | context [Mem.storebytes] => fail
  | context [Mem.load] => fail
  | context [Mem.loadbytes] => fail
  | context [Mem.free] => fail
  | context [Mem.range_perm] => fail
  | context [Mem.mem_contents] => fail
  | context [Mem.getN] => fail
  | context [gamma_model] => fail
  | context [gamma_base] => fail
  | context [gamma_loc] => fail
  | context [wf_model] => fail
  | context [wf_loc] => fail
  | context [wf_vou] => fail
  | context [cs_live] => fail
  | context [ModelCompCertBridge.match_cstate_le] => fail
  | context [ModelCompCertBridge.match_cstate] => fail
  | context [ModelCompCertBridge.match_env] => fail
  | context [mdl_cc_m1] => fail
  | context [mdl_cc_m2s] => fail
  | context [mdl_cc_m2b] => fail
  | context [mdl_cc_m1u] => fail
  | context [mdl_cc_mfrag] => fail
  | context [mdl_cc_mfree0] => fail
  | context [mdl_cc_m8] => fail
  | context [mdl_cc_m8s] => fail
  | context [mdl_cs_m0] => fail
  | context [mdl_cs_m1] => fail
  | context [mdl_cs_m2] => fail
  | context [mdl_cs_mfrag] => fail
  | context [mdl_cs_m8] => fail
  | context [mdl_cs_m8s] => fail
  | _ => idtac
  end.

Ltac sat_computable t ::=
  lazymatch t with
  | forall x : _, @?B x =>
      lazymatch B with
      | fun _ => ?C => mdl_computable_term t
      | _ => fail
      end
  | _ => mdl_computable_term t
  end.

(** * Part B: lemmas of the stage *)

#[export] Hint Resolve NegativeWitnesses.wenv_wf NegativeWitnesses.w_state_wf
  NegativeWitnesses.w_state_gamma NegativeWitnesses.w_loc_wf NegativeWitnesses.p_empty_gamma
  NegativeWitnesses.lb_state_wf NegativeWitnesses.lb_state_gamma : specreview_sat.
#[export] Hint Resolve bool_lat_laws LmapModel.gamma_v_top gamma_model_top : specreview_sat.

(** * Part C: lemmas of this file, and the tactics of its hints *)

Lemma mdl_aenv_wf : wf_env mdl_aenv.
Proof.
  intros b Hb. unfold mdl_aenv.
  destruct (Z.eqb_spec b 1) as [E1 | N1].
  - subst b. unfold wf_base_info. cbn. split; [lia |]. split; [| intros _; reflexivity].
    split; [unfold base_null, CvalTypes.base_null; lia | discriminate].
  - exact (NegativeWitnesses.wenv_wf b Hb).
Qed.
#[export] Hint Resolve mdl_aenv_wf : specreview_sat.

Lemma mdl_wenv8_wf : wf_env mdl_wenv8.
Proof.
  intros b Hb. unfold mdl_wenv8.
  destruct (Z.eqb_spec b 1) as [E1 | N1].
  - subst b. unfold wf_base_info. cbn.
    repeat split; try (unfold base_null, CvalTypes.base_null; lia); try discriminate;
      intros H; discriminate H.
  - exact (NegativeWitnesses.wenv_wf b Hb).
Qed.
#[export] Hint Resolve mdl_wenv8_wf : specreview_sat.

Lemma mdl_gamma_model_nil_p :
  gamma_model NegativeWitnesses.wenv true (MMap []) NegativeWitnesses.p_cs.
Proof.
  intros b Hb. simpl am_find. exact (NegativeWitnesses.p_empty_gamma b Hb).
Qed.
#[export] Hint Resolve mdl_gamma_model_nil_p : specreview_sat.

Lemma mdl_wf_model_top : forall env, wf_model env MTop.
Proof. intros env. exact Logic.I. Qed.
#[export] Hint Resolve mdl_wf_model_top : specreview_sat.

Lemma mdl_wf_model_bot : forall env, wf_model env MBottom.
Proof. intros env. exact Logic.I. Qed.
#[export] Hint Resolve mdl_wf_model_bot : specreview_sat.

Lemma mdl_wf_model_nil : forall env, wf_model env (MMap []).
Proof. intros env. exact (LmapModel.m_empty_wf env). Qed.
#[export] Hint Resolve mdl_wf_model_nil : specreview_sat.

Lemma mdl_lmb_nil_wf : forall V (ops : lat_ops V) env, wf_lmb ops env (LMBMap []).
Proof. intros V ops env. exact (lmb_empty_wf V ops env). Qed.
#[export] Hint Resolve mdl_lmb_nil_wf : specreview_sat.

Lemma mdl_bool_vle_refl : forall x, bool_vle x x.
Proof. intros x. unfold bool_vle. destruct x; reflexivity. Qed.
#[export] Hint Resolve mdl_bool_vle_refl : specreview_sat.

Lemma mdl_bool_vle_false_l : forall x, bool_vle false x.
Proof. intros x. unfold bool_vle. reflexivity. Qed.
#[export] Hint Resolve mdl_bool_vle_false_l : specreview_sat.

Lemma mdl_bool_vle_true_r : forall x, bool_vle x true.
Proof. intros x. unfold bool_vle. destruct x; reflexivity. Qed.
#[export] Hint Resolve mdl_bool_vle_true_r : specreview_sat.

(** Every law of [lat_laws] but [ll_eqb_sound] is a statement about the relation. *)
Lemma mdl_lat_laws_true : forall dib, lat_laws (bool_lat_ops dib) (fun _ _ : bool => True).
Proof.
  intros dib. constructor; try (intros; exact Logic.I).
  intros x y H. destruct x, y; cbv in H; congruence.
Qed.
#[export] Hint Resolve mdl_lat_laws_true : specreview_sat.

(** The empty map stands for the default [negb dib] at every valid bit: the constant [false] is
    below it. *)
Lemma mdl_gamma_lmb_nil_false : forall dib env,
  gamma_lmb (bool_lat_ops dib) bool_vle env (LMBMap []) (fun _ _ => false).
Proof.
  intros dib env b p _ (sz & Hs & Hp).
  exists (negb dib). split.
  - unfold lmb_get, lmb_find_bo, lmb_default_bo. cbn [am_find]. rewrite Hs.
    cbv beta iota. rewrite bo_get_create.
    destruct (Z.leb_spec 0 p) as [_ | Hn]; [| lia].
    destruct (Z.ltb_spec p sz) as [_ | Hn]; [| lia].
    reflexivity.
  - unfold bool_vle. reflexivity.
Qed.
#[export] Hint Resolve mdl_gamma_lmb_nil_false : specreview_sat.

Lemma mdl_loc8_wf : wf_loc mdl_loc8.
Proof. exact (NegativeWitnesses.ov_wf 8 ltac:(lia)). Qed.
#[export] Hint Resolve mdl_loc8_wf : specreview_sat.

Lemma mdl_loc8_gamma : gamma_loc mdl_loc8 1 0.
Proof. exact (NegativeWitnesses.ov_gamma 8). Qed.
#[export] Hint Resolve mdl_loc8_gamma : specreview_sat.

Lemma mdl_loc8_gamma_mul : gamma_loc mdl_loc8 1 (8 * 0).
Proof. exact mdl_loc8_gamma. Qed.
#[export] Hint Resolve mdl_loc8_gamma_mul : specreview_sat.

Lemma mdl_loc16_wf : wf_loc mdl_loc16.
Proof. exact (NegativeWitnesses.ov_wf 16 ltac:(lia)). Qed.
#[export] Hint Resolve mdl_loc16_wf : specreview_sat.

Lemma mdl_loc16_gamma : gamma_loc mdl_loc16 1 0.
Proof. exact (NegativeWitnesses.ov_gamma 16). Qed.
#[export] Hint Resolve mdl_loc16_gamma : specreview_sat.

Lemma mdl_loc16_gamma_mul : gamma_loc mdl_loc16 1 (8 * 0).
Proof. exact mdl_loc16_gamma. Qed.
#[export] Hint Resolve mdl_loc16_gamma_mul : specreview_sat.

Lemma mdl_loc32_wf : wf_loc mdl_loc32.
Proof. exact (NegativeWitnesses.ov_wf 32 ltac:(lia)). Qed.
#[export] Hint Resolve mdl_loc32_wf : specreview_sat.

Lemma mdl_loc32_gamma : gamma_loc mdl_loc32 1 0.
Proof. exact (NegativeWitnesses.ov_gamma 32). Qed.
#[export] Hint Resolve mdl_loc32_gamma : specreview_sat.

Lemma mdl_loc32_gamma_mul : gamma_loc mdl_loc32 1 (8 * 0).
Proof. exact mdl_loc32_gamma. Qed.
#[export] Hint Resolve mdl_loc32_gamma_mul : specreview_sat.

Lemma mdl_loc64_wf : wf_loc mdl_loc64.
Proof. exact (NegativeWitnesses.ov_wf 64 ltac:(lia)). Qed.
#[export] Hint Resolve mdl_loc64_wf : specreview_sat.

Lemma mdl_loc64_gamma : gamma_loc mdl_loc64 1 0.
Proof. exact (NegativeWitnesses.ov_gamma 64). Qed.
#[export] Hint Resolve mdl_loc64_gamma : specreview_sat.

Lemma mdl_loc64_gamma_mul : gamma_loc mdl_loc64 1 (8 * 0).
Proof. exact mdl_loc64_gamma. Qed.
#[export] Hint Resolve mdl_loc64_gamma_mul : specreview_sat.

Lemma mdl_loc_top_wf : wf_loc mdl_loc_top.
Proof. split; [exact (proj1 (NegativeWitnesses.ov_wf 8 ltac:(lia))) | exact Logic.I]. Qed.
#[export] Hint Resolve mdl_loc_top_wf : specreview_sat.

Lemma mdl_loc_top_gamma : gamma_loc mdl_loc_top 1 0.
Proof. exact (NegativeWitnesses.ov_gamma 8). Qed.
#[export] Hint Resolve mdl_loc_top_gamma : specreview_sat.

Lemma mdl_loc_top_gamma_mul : gamma_loc mdl_loc_top 1 (8 * 0).
Proof. exact mdl_loc_top_gamma. Qed.
#[export] Hint Resolve mdl_loc_top_gamma_mul : specreview_sat.

Lemma mdl_w_loc_gamma_1 : gamma_loc NegativeWitnesses.w_loc 1 0.
Proof. unfold gamma_loc, gamma_addr, NegativeWitnesses.w_loc. simpl. eexists. split; [reflexivity |]. split; [cbn; lia | split; [cbn; lia | reflexivity]]. Qed.
#[export] Hint Resolve mdl_w_loc_gamma_1 : specreview_sat.

Lemma mdl_w_loc_gamma_1_mul : gamma_loc NegativeWitnesses.w_loc 1 (8 * 0).
Proof. exact mdl_w_loc_gamma_1. Qed.
#[export] Hint Resolve mdl_w_loc_gamma_1_mul : specreview_sat.

Lemma mdl_w_loc_gamma_2 : gamma_loc NegativeWitnesses.w_loc 2 0.
Proof. unfold gamma_loc, gamma_addr, NegativeWitnesses.w_loc. simpl. eexists. split; [reflexivity |]. split; [cbn; lia | split; [cbn; lia | reflexivity]]. Qed.
#[export] Hint Resolve mdl_w_loc_gamma_2 : specreview_sat.

Lemma mdl_w_loc_gamma_2_mul : gamma_loc NegativeWitnesses.w_loc 2 (8 * 0).
Proof. exact mdl_w_loc_gamma_2. Qed.
#[export] Hint Resolve mdl_w_loc_gamma_2_mul : specreview_sat.

Lemma mdl_gamma_vou_val_top_int : forall z, gamma_vou_val vou_top (CV_int z).
Proof. intros z. exact Logic.I. Qed.
#[export] Hint Resolve mdl_gamma_vou_val_top_int : specreview_sat.

Lemma mdl_om8_1_wf : wf_offsetmap mdl_om8_1.
Proof. exact (om_create_wf 8 (vou_singleton 1) 8 (vou_singleton_wf 1)). Qed.
#[export] Hint Resolve mdl_om8_1_wf : specreview_sat.

Lemma mdl_om8_1_gamma : gamma_offsetmap true mdl_om8_1 mdl_bits1.
Proof.
  unfold mdl_om8_1, mdl_bits1. rewrite NegativeWitnesses.om_val_1.
  exact (NegativeWitnesses.gamma_slice8 1).
Qed.
#[export] Hint Resolve mdl_om8_1_gamma : specreview_sat.

Lemma mdl_om8_1_gamma_wcs : forall b,
  gamma_offsetmap true mdl_om8_1 (cs_mem NegativeWitnesses.w_cs b).
Proof. intros b. exact mdl_om8_1_gamma. Qed.
#[export] Hint Resolve mdl_om8_1_gamma_wcs : specreview_sat.

Lemma mdl_all_bits1 : forall w, cword_all_bits w mdl_bits1.
Proof.
  intros w k _. unfold mdl_bits1, NegativeWitnesses.mem_of, cword_of_Z. eexists. reflexivity.
Qed.
#[export] Hint Resolve mdl_all_bits1 : specreview_sat.

Lemma mdl_all_bits_w_cs : forall b o n, cword_all_bits n (cs_read NegativeWitnesses.w_cs b o).
Proof. intros b o n k _. eexists. reflexivity. Qed.
#[export] Hint Resolve mdl_all_bits_w_cs : specreview_sat.

Lemma mdl_gamma_base_value : forall le bi om live (M : BitVal.mem),
  (bi_kind bi <> BKAllocated -> live = true) ->
  (live = true -> gamma_offsetmap le om M) ->
  gamma_base le bi (Value om) live M.
Proof.
  intros le bi om live M H1 H2. unfold gamma_base.
  destruct (bi_validity bi); try exact Logic.I;
    (split; [exact H1 | intros Hl; exists om; split; [reflexivity | exact (H2 Hl)]]).
Qed.
#[export] Hint Resolve mdl_gamma_base_value : specreview_sat.

(** An offsetmap of [vou_top] describes every memory (om_create_sound, OffsetmapSpec.v:716). *)
Lemma mdl_om_create_top_sound : forall le size size_v (M : BitVal.mem),
  0 < size -> 0 < size_v -> gamma_offsetmap le (om_create size vou_top size_v) M.
Proof.
  intros le size size_v M Hs Hv.
  apply om_create_sound; [exact vou_top_wf | exact Hs | exact Hv |].
  intros w0 _ _ _. exists (fun k => M (k + w0)). split.
  - apply LmapModel.gamma_v_top.
  - intros p _. cbv beta. f_equal. lia.
Qed.
#[export] Hint Resolve mdl_om_create_top_sound : specreview_sat.

Lemma mdl_gamma_base_w : forall b,
  gamma_base true (NegativeWitnesses.wenv b) (Value mdl_om8_1)
    (cs_live NegativeWitnesses.w_cs b) (cs_mem NegativeWitnesses.w_cs b).
Proof.
  intros b. apply mdl_gamma_base_value; [intros _; reflexivity | intros _; exact mdl_om8_1_gamma].
Qed.
#[export] Hint Resolve mdl_gamma_base_w : specreview_sat.

(** The default offsetmaps describe p_cs (p_empty_gamma, NegativeWitnesses.v:598, unfolded). *)
Lemma mdl_p_cs_default : forall b, 0 <= b ->
  gamma_base true (NegativeWitnesses.wenv b) (default_offsetmap (NegativeWitnesses.wenv b))
    (cs_live NegativeWitnesses.p_cs b) (cs_mem NegativeWitnesses.p_cs b).
Proof. intros b Hb. exact (NegativeWitnesses.p_empty_gamma b Hb). Qed.
#[export] Hint Resolve mdl_p_cs_default : specreview_sat.

Lemma mdl_cs_agree_outside_refl : forall P cs, LmapModel.cs_agree_outside P cs cs.
Proof. intros P cs b _. split; [reflexivity | intros p; reflexivity]. Qed.
#[export] Hint Resolve mdl_cs_agree_outside_refl : specreview_sat.

Lemma mdl_cs_agree_except_refl : forall cs b, LmapModel.cs_agree_except cs cs b.
Proof. intros cs b b' _. split; [reflexivity | intros p; reflexivity]. Qed.
#[export] Hint Resolve mdl_cs_agree_except_refl : specreview_sat.

(** Base 1 is live in the concrete states (by conversion: no memory is read). *)
Lemma mdl_live_wcs : forall b, cs_live NegativeWitnesses.w_cs b = true.
Proof. intros b. reflexivity. Qed.
#[export] Hint Resolve mdl_live_wcs : specreview_sat.

Lemma mdl_live_pcs : forall b, cs_live NegativeWitnesses.p_cs b = true.
Proof. intros b. reflexivity. Qed.
#[export] Hint Resolve mdl_live_pcs : specreview_sat.

Lemma mdl_live_m1 : cs_live mdl_cs_m1 1 = true.
Proof. reflexivity. Qed.
#[export] Hint Resolve mdl_live_m1 : specreview_sat.

Lemma mdl_live_m2 : cs_live mdl_cs_m2 1 = true.
Proof. reflexivity. Qed.
#[export] Hint Resolve mdl_live_m2 : specreview_sat.

Lemma mdl_live_mfrag : cs_live mdl_cs_mfrag 1 = true.
Proof. reflexivity. Qed.
#[export] Hint Resolve mdl_live_mfrag : specreview_sat.

(** ** Tactics of the hints

    [mdl_crunch] closes a premise on concrete values: computed (only where [sat_computable] allows
    it), then taken apart into its conjunctions, disjunctions, list elements and witnesses, each
    leaf closed by computation, [lia], or a contradiction among its hypotheses. It closes the goal
    or fails. *)

Ltac mdl_vm := lazymatch goal with |- ?G => sat_computable G end; vm_compute.

Ltac mdl_refute :=
  intros;
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : @ex _ _ |- _ => destruct H
         | H : _ \/ _ |- _ => destruct H
         end;
  solve [ contradiction | discriminate | congruence | lia ].

Ltac mdl_close_atom :=
  first [ exact Logic.I | reflexivity | (intros; exact Logic.I) | lia | mdl_refute ].

Ltac mdl_crunch :=
  lazymatch goal with
  | |- ?G =>
      tryif has_evar G then mdl_crunch_ev
      else first [ mdl_close_atom
                 | (mdl_vm; first [ mdl_close_atom | mdl_crunch_struct ])
                 | mdl_crunch_struct ]
  end
with mdl_crunch_struct :=
  first [ (split; mdl_crunch)
        | apply Forall_nil
        | (apply Forall_cons; mdl_crunch)
        | (left; mdl_crunch)
        | (right; mdl_crunch)
        | (eexists; mdl_crunch) ]
with mdl_crunch_ev :=
  first [ reflexivity
        | (split; [ mdl_crunch_ev | mdl_crunch ])
        | (eexists; mdl_crunch_ev) ].

(** A bit in the range of a base: its size computed from the environment. *)
Ltac mdl_destruct_in_range :=
  repeat match goal with
         | H : LmapBitwise.in_range _ _ _ |- _ =>
             let sz := fresh "sz" in
             let Hs := fresh "Hs" in
             let Hr := fresh "Hr" in
             destruct H as (sz & Hs & Hr);
             first [ (let T := type of Hs in sat_computable T; vm_compute in Hs) | idtac ];
             first [ discriminate Hs | (injection Hs as Hs; subst sz) | idtac ]
         end.

#[export] Hint Extern 2 (wf_zone _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (gamma_zone _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (wf_itvs _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (gamma_itvs _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (wf_addr _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (gamma_addr _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LocationsExt.wf_addr_ext _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LocationsExt.gamma_addr_ext _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LocationsExt.wf_loc_ext _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LocationsExt.gamma_loc_ext _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (wf_ival_in _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (gamma_ival_in _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (wf_ival_in_ext _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (gamma_ival_in_ext _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (TrOffset.valid_access _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (MemoryZone.valid_bit _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LmapBitwise.in_range _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LocationsSpec.possibly_valid _ _ _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LocationsSpec.surely_valid _ _ _ _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (wf_bs _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (bs_mem _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (LmapBitwise.wf_bo _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (wf_offsetmap _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 2 (Z.le _ _) => (mdl_destruct_in_range; lia) : specreview_sat.
#[export] Hint Extern 2 (Z.lt _ _) => (mdl_destruct_in_range; lia) : specreview_sat.
#[export] Hint Extern 3 (@ex _ _) => mdl_crunch : specreview_sat.
#[export] Hint Extern 3 False => mdl_refute : specreview_sat.

Lemma mdl_sat_z_intersects :
  exists b p,
    gamma_zone (ModelTypes.ZMap [(1, IItvList [(0, 7)])]) b p /\
    gamma_zone (ModelTypes.ZMap [(1, IItvList [(0, 7)])]) b p.
Proof.
  exists 1, 0. repeat split; mdl_crunch.
Qed.
#[export] Hint Resolve mdl_sat_z_intersects : specreview_sat.

Lemma mdl_sat_z_valid_intersects :
  exists b p,
    MemoryZone.valid_bit NegativeWitnesses.wenv b p /\
    gamma_zone (ModelTypes.ZMap [(1, IItvList [(0, 7)])]) b p /\
    gamma_zone (ModelTypes.ZMap [(1, IItvList [(0, 7)])]) b p.
Proof.
  exists 1, 0. repeat split; mdl_crunch.
Qed.
#[export] Hint Resolve mdl_sat_z_valid_intersects : specreview_sat.

(** A hypothesis that cannot hold: [In _ []], [False], a disequality whose sides compute to the
    same value (such as [am_find b [] <> None]), a bit in the range of a base that has no size
    (an invalid base of [wenv]: a premise [forall p, in_range env b p -> ...] then holds at such
    a base), or a bit in the empty zone. *)
#[export] Hint Extern 1 =>
  match goal with
  | H : In _ [] |- _ => exact (False_ind _ H)
  | H : False |- _ => exact (False_ind _ H)
  | H : _ <> _ |- _ => exact (False_ind _ (H eq_refl))
  | H : LmapBitwise.in_range _ _ _ |- _ => solve [ mdl_destruct_in_range ]
  | H : gamma_zone (ModelTypes.ZMap []) _ _ |- _ => solve [ cbv in H; mdl_refute ]
  end : specreview_sat.

(** * Part D: lemmas over CompCert memories

    Each equation a premise states about a memory operation is proved here in the form the premise
    takes once its variables hold the values above (block [Z.to_pos 1], offset 0, sizes
    [Z.of_nat 1] or 1), and registered. *)

Local Transparent Mem.alloc Mem.free Mem.store Mem.load Mem.loadbytes Mem.storebytes.

Lemma mdl_alloc1_eq : Mem.alloc Mem.empty 0 1 = (mdl_cc_m1, 1%positive).
Proof.
  unfold mdl_cc_m1.
  destruct (Mem.alloc Mem.empty 0 1) as [m b] eqn:E. simpl. f_equal.
  rewrite (Mem.alloc_result _ _ _ _ _ E). apply Mem.nextblock_empty.
Qed.
#[export] Hint Resolve mdl_alloc1_eq : specreview_sat.

(** ** Correspondence of the concrete states with the memories *)

Lemma mdl_match_cs_of : forall live M,
  (forall b, 0 < b -> live b = true -> Mem.valid_block M (Z.to_pos b)) ->
  ModelCompCertBridge.match_cstate_le true M (mdl_cs_of live M).
Proof. intros live M Hv. split; [exact Hv | intros b _ p; reflexivity]. Qed.

Lemma mdl_match_m0 : ModelCompCertBridge.match_cstate_le true Mem.empty mdl_cs_m0.
Proof. unfold mdl_cs_m0. apply mdl_match_cs_of. intros b _ H. cbv beta in H. discriminate H. Qed.
#[export] Hint Resolve mdl_match_m0 : specreview_sat.

Lemma mdl_match_m0_cc : ModelCompCertBridge.match_cstate Mem.empty mdl_cs_m0.
Proof. exact mdl_match_m0. Qed.
#[export] Hint Resolve mdl_match_m0_cc : specreview_sat.

(** No base of [mdl_cs_m0] is live: [match_env] holds for every environment and memory. *)
Lemma mdl_match_env_m0 : forall env M, ModelCompCertBridge.match_env env M mdl_cs_m0.
Proof.
  intros env M b _ H. unfold mdl_cs_m0, mdl_cs_of in H. cbn [cs_live] in H. discriminate H.
Qed.
#[export] Hint Resolve mdl_match_env_m0 : specreview_sat.

Lemma mdl_live1_one : forall b, mdl_live1 b = true -> b = 1.
Proof.
  intros b. unfold mdl_live1, ModelCompCertBridge.cs_alloc, cs_set_live, cs_set_mem.
  cbn [cs_live].
  destruct (Z.eqb_spec b 1) as [E | N]; [intros _; exact E |].
  unfold mdl_cs_m0, mdl_cs_of. cbn [cs_live]. intros Hf. discriminate Hf.
Qed.

Lemma mdl_valid_m1 : Mem.valid_block mdl_cc_m1 1%positive.
Proof. eapply Mem.valid_new_block. exact mdl_alloc1_eq. Qed.

Lemma mdl_match_m1 : ModelCompCertBridge.match_cstate_le true mdl_cc_m1 mdl_cs_m1.
Proof.
  unfold mdl_cs_m1. apply mdl_match_cs_of.
  intros b _ H. rewrite (mdl_live1_one b H). exact mdl_valid_m1.
Qed.
#[export] Hint Resolve mdl_match_m1 : specreview_sat.

Lemma mdl_match_m1_cc : ModelCompCertBridge.match_cstate mdl_cc_m1 mdl_cs_m1.
Proof. exact mdl_match_m1. Qed.
#[export] Hint Resolve mdl_match_m1_cc : specreview_sat.

Lemma mdl_match_env_live : forall env M cs cs',
  ModelCompCertBridge.match_env env M cs -> (forall b, cs_live cs' b = cs_live cs b) ->
  ModelCompCertBridge.match_env env M cs'.
Proof.
  intros env M cs cs' He Hl b Hb Hlive. apply (He b Hb). rewrite <- Hl. exact Hlive.
Qed.

(** The allocation of block 1 (compcert_alloc_match_env, ModelCompCertBridge.v:370). *)
Lemma mdl_match_env_m1 : ModelCompCertBridge.match_env NegativeWitnesses.wenv mdl_cc_m1 mdl_cs_m1.
Proof.
  apply (mdl_match_env_live _ _ (ModelCompCertBridge.cs_alloc true mdl_cs_m0 (Z.pos 1%positive))).
  - apply (ModelCompCertBridge.compcert_alloc_match_env
             true NegativeWitnesses.wenv mdl_cs_m0 Mem.empty mdl_cc_m1 1%positive 1).
    + lia.
    + exact NegativeWitnesses.wenv_wf.
    + apply mdl_match_env_m0.
    + vm_compute. reflexivity.
    + reflexivity.
    + exact mdl_alloc1_eq.
  - intros b. reflexivity.
Qed.
#[export] Hint Resolve mdl_match_env_m1 : specreview_sat.

(** ** The store of the byte 1 *)

Lemma mdl_va_m1 : forall chunk p, size_chunk chunk <= 1 ->
  Mem.valid_access mdl_cc_m1 chunk 1%positive 0 p.
Proof.
  intros chunk p Hsz. split.
  - intros q Hq. eapply Mem.perm_implies;
      [ apply (Mem.perm_alloc_2 _ _ _ _ _ mdl_alloc1_eq); lia | constructor ].
  - exists 0. reflexivity.
Qed.

Lemma mdl_store_eq :
  Mem.store Mint8unsigned mdl_cc_m1 1%positive 0 (Vint (Int.repr 1)) = Some mdl_cc_m2s.
Proof.
  unfold mdl_cc_m2s.
  destruct (Mem.valid_access_store mdl_cc_m1 Mint8unsigned 1%positive 0 (Vint (Int.repr 1))
              (mdl_va_m1 Mint8unsigned Writable ltac:(simpl; lia))) as [m' E].
  rewrite E. reflexivity.
Qed.

Lemma mdl_store_eq_h :
  Mem.store Mint8unsigned mdl_cc_m1 (Z.to_pos 1) 0 (Vint (Int.repr 1)) = Some mdl_cc_m2s.
Proof. exact mdl_store_eq. Qed.
#[export] Hint Resolve mdl_store_eq_h : specreview_sat.

Lemma mdl_valid_m2s : Mem.valid_block mdl_cc_m2s 1%positive.
Proof. eapply Mem.store_valid_block_1; [exact mdl_store_eq | exact mdl_valid_m1]. Qed.

Lemma mdl_match_m2 : ModelCompCertBridge.match_cstate_le true mdl_cc_m2s mdl_cs_m2.
Proof.
  unfold mdl_cs_m2. apply mdl_match_cs_of.
  intros b _ H. rewrite (mdl_live1_one b H). exact mdl_valid_m2s.
Qed.
#[export] Hint Resolve mdl_match_m2 : specreview_sat.

Lemma mdl_match_m2_cc : ModelCompCertBridge.match_cstate mdl_cc_m2s mdl_cs_m2.
Proof. exact mdl_match_m2. Qed.
#[export] Hint Resolve mdl_match_m2_cc : specreview_sat.

Lemma mdl_match_env_m2 : ModelCompCertBridge.match_env NegativeWitnesses.wenv mdl_cc_m2s mdl_cs_m2.
Proof.
  apply (ModelCompCertBridge.match_env_same_perm NegativeWitnesses.wenv mdl_cc_m1 mdl_cc_m2s
           mdl_cs_m1 mdl_cs_m2 mdl_match_env_m1).
  - intros blk q k p. split.
    + intros H. eapply Mem.perm_store_2; [exact mdl_store_eq | exact H].
    + intros H. eapply Mem.perm_store_1; [exact mdl_store_eq | exact H].
  - intros b. reflexivity.
Qed.
#[export] Hint Resolve mdl_match_env_m2 : specreview_sat.

(** ** Storebytes into the fresh block *)

Lemma mdl_range_perm_m1 : forall lo hi k p, 0 <= lo -> hi <= 1 ->
  Mem.range_perm mdl_cc_m1 1%positive lo hi k p.
Proof.
  intros lo hi k p Hlo Hhi q Hq. eapply Mem.perm_implies;
    [ apply (Mem.perm_alloc_2 _ _ _ _ _ mdl_alloc1_eq); lia | constructor ].
Qed.

(** The form of the premise of compcert_storebytes_bo_add_binding_ival_sound
    (ModelCompCertBridge.v:1289) at [[Undef]]. *)
Lemma mdl_range_perm_m1_h :
  Mem.range_perm mdl_cc_m1 (Z.to_pos 1) 0 (0 + Z.of_nat (length [Undef])) Cur Writable.
Proof. exact (mdl_range_perm_m1 0 1 Cur Writable ltac:(lia) ltac:(lia)). Qed.
#[export] Hint Resolve mdl_range_perm_m1_h : specreview_sat.

Lemma mdl_storebytes_gen : forall bytes, (length bytes <= 1)%nat ->
  Mem.storebytes mdl_cc_m1 1%positive 0 bytes =
  Some (match Mem.storebytes mdl_cc_m1 1%positive 0 bytes with
        | Some m => m
        | None => mdl_cc_m1
        end).
Proof.
  intros bytes Hl.
  assert (Hrp : Mem.range_perm mdl_cc_m1 1%positive 0 (0 + Z.of_nat (length bytes)) Cur Writable)
    by (apply mdl_range_perm_m1; lia).
  destruct (Mem.range_perm_storebytes mdl_cc_m1 1%positive 0 bytes Hrp) as [m' E].
  rewrite E. reflexivity.
Qed.

Lemma mdl_storebytes_m2b :
  Mem.storebytes mdl_cc_m1 1%positive 0 (inj_bytes (encode_int_le true 1%nat 1)) = Some mdl_cc_m2b.
Proof. unfold mdl_cc_m2b. apply mdl_storebytes_gen. vm_compute. lia. Qed.

Lemma mdl_storebytes_m2b_h :
  Mem.storebytes mdl_cc_m1 (Z.to_pos 1) 0 (inj_bytes (encode_int_le true 1%nat 1)) =
  Some mdl_cc_m2b.
Proof. exact mdl_storebytes_m2b. Qed.
#[export] Hint Resolve mdl_storebytes_m2b_h : specreview_sat.

Lemma mdl_storebytes_m1u : Mem.storebytes mdl_cc_m1 1%positive 0 [Undef] = Some mdl_cc_m1u.
Proof. unfold mdl_cc_m1u. apply mdl_storebytes_gen. simpl. lia. Qed.

Lemma mdl_storebytes_m1u_h : Mem.storebytes mdl_cc_m1 (Z.to_pos 1) 0 [Undef] = Some mdl_cc_m1u.
Proof. exact mdl_storebytes_m1u. Qed.
#[export] Hint Resolve mdl_storebytes_m1u_h : specreview_sat.

Lemma mdl_storebytes_mfrag :
  Mem.storebytes mdl_cc_m1 1%positive 0 [Fragment Vundef Q32 0%nat] = Some mdl_cc_mfrag.
Proof. unfold mdl_cc_mfrag. apply mdl_storebytes_gen. simpl. lia. Qed.

Lemma mdl_storebytes_mfrag_h :
  Mem.storebytes mdl_cc_m1 (Z.to_pos 1) 0 [Fragment Vundef Q32 0%nat] = Some mdl_cc_mfrag.
Proof. exact mdl_storebytes_mfrag. Qed.
#[export] Hint Resolve mdl_storebytes_mfrag_h : specreview_sat.

Lemma mdl_valid_mfrag : Mem.valid_block mdl_cc_mfrag 1%positive.
Proof. eapply Mem.storebytes_valid_block_1; [exact mdl_storebytes_mfrag | exact mdl_valid_m1]. Qed.

Lemma mdl_match_mfrag : ModelCompCertBridge.match_cstate_le true mdl_cc_mfrag mdl_cs_mfrag.
Proof.
  unfold mdl_cs_mfrag. apply mdl_match_cs_of.
  intros b _ H. rewrite (mdl_live1_one b H). exact mdl_valid_mfrag.
Qed.
#[export] Hint Resolve mdl_match_mfrag : specreview_sat.

Lemma mdl_match_mfrag_cc : ModelCompCertBridge.match_cstate mdl_cc_mfrag mdl_cs_mfrag.
Proof. exact mdl_match_mfrag. Qed.
#[export] Hint Resolve mdl_match_mfrag_cc : specreview_sat.

(** match_env_storebytes, ModelCompCertBridge.v:212. *)
Lemma mdl_match_env_mfrag :
  ModelCompCertBridge.match_env NegativeWitnesses.wenv mdl_cc_mfrag mdl_cs_mfrag.
Proof.
  apply (ModelCompCertBridge.match_env_storebytes NegativeWitnesses.wenv mdl_cc_m1 mdl_cc_mfrag
           mdl_cs_m1 mdl_cs_mfrag 1%positive 0 [Fragment Vundef Q32 0%nat] mdl_match_env_m1
           mdl_storebytes_mfrag).
  intros b. reflexivity.
Qed.
#[export] Hint Resolve mdl_match_env_mfrag : specreview_sat.

(** ** Loads of the stored byte *)

Lemma mdl_load_gen : forall chunk m b ofs v,
  Mem.valid_access m chunk b ofs Readable ->
  decode_val chunk (Mem.getN (size_chunk_nat chunk) ofs (PMap.get b (Mem.mem_contents m))) = v ->
  Mem.load chunk m b ofs = Some v.
Proof.
  intros chunk m b ofs v Hva Hdec.
  destruct (Mem.valid_access_load m chunk b ofs Hva) as [v' E].
  rewrite E. f_equal. rewrite <- Hdec. exact (Mem.load_result _ _ _ _ _ E).
Qed.

Lemma mdl_m2s_contents :
  PMap.get 1%positive (Mem.mem_contents mdl_cc_m2s) =
  Mem.setN (encode_val Mint8unsigned (Vint (Int.repr 1))) 0
    (PMap.get 1%positive (Mem.mem_contents mdl_cc_m1)).
Proof. rewrite (Mem.store_mem_contents _ _ _ _ _ _ mdl_store_eq). apply PMap.gss. Qed.

Lemma mdl_va_m2s : forall chunk p, size_chunk chunk <= 1 ->
  Mem.valid_access mdl_cc_m2s chunk 1%positive 0 p.
Proof.
  intros chunk p Hsz.
  eapply Mem.store_valid_access_1; [exact mdl_store_eq | apply mdl_va_m1; exact Hsz].
Qed.

Lemma mdl_load_u8 : Mem.load Mint8unsigned mdl_cc_m2s (Z.to_pos 1) 0 = Some (Vint (Int.repr 1)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m2s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m2s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_u8 : specreview_sat.

Lemma mdl_load_s8 : Mem.load Mint8signed mdl_cc_m2s (Z.to_pos 1) 0 = Some (Vint (Int.repr 1)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m2s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m2s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_s8 : specreview_sat.

Lemma mdl_load_bool : Mem.load Mbool mdl_cc_m2s (Z.to_pos 1) 0 = Some (Vint (Int.repr 1)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m2s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m2s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_bool : specreview_sat.

(** ** Loadbytes *)

Lemma mdl_loadbytes_m1_pos : Mem.loadbytes mdl_cc_m1 1%positive 0 1 = Some [Undef].
Proof.
  unfold Mem.loadbytes.
  match goal with
  | |- context [Mem.range_perm_dec ?a ?b ?c ?d ?e ?f] =>
      destruct (Mem.range_perm_dec a b c d e f) as [_ | Hn]
  end.
  - vm_compute. reflexivity.
  - exfalso. apply Hn. apply mdl_range_perm_m1; lia.
Qed.

Lemma mdl_loadbytes_m1 : Mem.loadbytes mdl_cc_m1 (Z.to_pos 1) 0 (Z.of_nat 1) = Some [Undef].
Proof. exact mdl_loadbytes_m1_pos. Qed.
#[export] Hint Resolve mdl_loadbytes_m1 : specreview_sat.

(** The form of the memcpy statements, whose size is a [Z] variable. *)
Lemma mdl_loadbytes_m1_z : Mem.loadbytes mdl_cc_m1 (Z.to_pos 1) 0 1 = Some [Undef].
Proof. exact mdl_loadbytes_m1_pos. Qed.
#[export] Hint Resolve mdl_loadbytes_m1_z : specreview_sat.

Lemma mdl_loadbytes_m2s_pos :
  Mem.loadbytes mdl_cc_m2s 1%positive 0 (size_chunk Mint8unsigned) =
  Some (encode_val Mint8unsigned (Vint (Int.repr 1))).
Proof. eapply Mem.loadbytes_store_same. exact mdl_store_eq. Qed.

Lemma mdl_loadbytes_m2s :
  Mem.loadbytes mdl_cc_m2s (Z.to_pos 1) 0 (Z.of_nat 1) = Some [Byte (Byte.repr 1)].
Proof.
  change (Z.to_pos 1) with 1%positive. change (Z.of_nat 1) with (size_chunk Mint8unsigned).
  rewrite mdl_loadbytes_m2s_pos. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_loadbytes_m2s : specreview_sat.

Lemma mdl_loadbytes_mfrag_pos :
  Mem.loadbytes mdl_cc_mfrag 1%positive 0 (Z.of_nat (length [Fragment Vundef Q32 0%nat])) =
  Some [Fragment Vundef Q32 0%nat].
Proof. eapply Mem.loadbytes_storebytes_same. exact mdl_storebytes_mfrag. Qed.

Lemma mdl_loadbytes_mfrag :
  Mem.loadbytes mdl_cc_mfrag (Z.to_pos 1) 0 (Z.of_nat 1) = Some [Fragment Vundef Q32 0%nat].
Proof. exact mdl_loadbytes_mfrag_pos. Qed.
#[export] Hint Resolve mdl_loadbytes_mfrag : specreview_sat.

(** ** The fragment byte *)

Lemma mdl_mfrag_contents :
  PMap.get 1%positive (Mem.mem_contents mdl_cc_mfrag) =
  Mem.setN [Fragment Vundef Q32 0%nat] 0 (PMap.get 1%positive (Mem.mem_contents mdl_cc_m1)).
Proof. rewrite (Mem.storebytes_mem_contents _ _ _ _ _ mdl_storebytes_mfrag). apply PMap.gss. Qed.

Lemma mdl_mfrag_get :
  ZMap.get 0 (PMap.get 1%positive (Mem.mem_contents mdl_cc_mfrag)) = Fragment Vundef Q32 0%nat.
Proof. rewrite mdl_mfrag_contents. vm_compute. reflexivity. Qed.

(** The form of the premise of compcert_loadbytes_fragment_flag_sound (ModelCompCertBridge.v:727)
    at offset 0 and index 0. *)
Lemma mdl_mfrag_get_h :
  ZMap.get (0 + 0) (PMap.get (Z.to_pos 1) (Mem.mem_contents mdl_cc_mfrag)) =
  Fragment Vundef Q32 0%nat.
Proof. exact mdl_mfrag_get. Qed.
#[export] Hint Resolve mdl_mfrag_get_h : specreview_sat.

(** ** Free *)

Lemma mdl_free_empty : Mem.free Mem.empty 1%positive 1 1 = Some mdl_cc_mfree0.
Proof.
  unfold Mem.free.
  match goal with
  | |- context [Mem.range_perm_dec ?a ?b ?c ?d ?e ?f] =>
      destruct (Mem.range_perm_dec a b c d e f) as [_ | Hn]
  end.
  - reflexivity.
  - exfalso. apply Hn. intros q Hq. lia.
Qed.

Lemma mdl_free_empty_h : Mem.free Mem.empty (Z.to_pos 1) 1 1 = Some mdl_cc_mfree0.
Proof. exact mdl_free_empty. Qed.
#[export] Hint Resolve mdl_free_empty_h : specreview_sat.

(** ** 8-byte block for 16/32/64-bit loads and stores *)

Lemma mdl_live_m8 : cs_live mdl_cs_m8 1 = true.
Proof. reflexivity. Qed.
#[export] Hint Resolve mdl_live_m8 : specreview_sat.

Lemma mdl_live_m8s : cs_live mdl_cs_m8s 1 = true.
Proof. reflexivity. Qed.
#[export] Hint Resolve mdl_live_m8s : specreview_sat.

Lemma mdl_alloc8_eq : Mem.alloc Mem.empty 0 8 = (mdl_cc_m8, 1%positive).
Proof.
  unfold mdl_cc_m8.
  destruct (Mem.alloc Mem.empty 0 8) as [m b] eqn:E. simpl. f_equal.
  rewrite (Mem.alloc_result _ _ _ _ _ E). apply Mem.nextblock_empty.
Qed.

Lemma mdl_valid_m8 : Mem.valid_block mdl_cc_m8 1%positive.
Proof. eapply Mem.valid_new_block. exact mdl_alloc8_eq. Qed.

Lemma mdl_match_m8 : ModelCompCertBridge.match_cstate_le true mdl_cc_m8 mdl_cs_m8.
Proof.
  unfold mdl_cs_m8. apply mdl_match_cs_of.
  intros b _ H. rewrite (mdl_live1_one b H). exact mdl_valid_m8.
Qed.
#[export] Hint Resolve mdl_match_m8 : specreview_sat.

Lemma mdl_match_m8_cc : ModelCompCertBridge.match_cstate mdl_cc_m8 mdl_cs_m8.
Proof. exact mdl_match_m8. Qed.
#[export] Hint Resolve mdl_match_m8_cc : specreview_sat.

Lemma mdl_match_env_m8 : ModelCompCertBridge.match_env mdl_wenv8 mdl_cc_m8 mdl_cs_m8.
Proof.
  apply (mdl_match_env_live _ _ (ModelCompCertBridge.cs_alloc true mdl_cs_m0 (Z.pos 1%positive))).
  - apply (ModelCompCertBridge.compcert_alloc_match_env
             true mdl_wenv8 mdl_cs_m0 Mem.empty mdl_cc_m8 1%positive 8).
    + lia.
    + exact mdl_wenv8_wf.
    + apply mdl_match_env_m0.
    + vm_compute. reflexivity.
    + reflexivity.
    + exact mdl_alloc8_eq.
  - intros b. reflexivity.
Qed.
#[export] Hint Resolve mdl_match_env_m8 : specreview_sat.

Lemma mdl_va_m8 : forall chunk p, size_chunk chunk <= 8 ->
  Mem.valid_access mdl_cc_m8 chunk 1%positive 0 p.
Proof.
  intros chunk p Hsz. split.
  - intros q Hq. eapply Mem.perm_implies;
      [ apply (Mem.perm_alloc_2 _ _ _ _ _ mdl_alloc8_eq); lia | constructor ].
  - exists 0. reflexivity.
Qed.

Lemma mdl_store_i64_eq :
  Mem.store Mint64 mdl_cc_m8 1%positive 0 (Vlong (Int64.repr 0)) = Some mdl_cc_m8s.
Proof.
  unfold mdl_cc_m8s.
  destruct (Mem.valid_access_store mdl_cc_m8 Mint64 1%positive 0 (Vlong (Int64.repr 0))
              (mdl_va_m8 Mint64 Writable ltac:(simpl; lia))) as [m' E].
  rewrite E. reflexivity.
Qed.

Lemma mdl_store_i64_h :
  Mem.store Mint64 mdl_cc_m8 (Z.to_pos 1) 0 (Vlong (Int64.repr 0)) = Some mdl_cc_m8s.
Proof. exact mdl_store_i64_eq. Qed.
#[export] Hint Resolve mdl_store_i64_h : specreview_sat.

Lemma mdl_valid_m8s : Mem.valid_block mdl_cc_m8s 1%positive.
Proof. eapply Mem.store_valid_block_1; [exact mdl_store_i64_eq | exact mdl_valid_m8]. Qed.

Lemma mdl_match_m8s : ModelCompCertBridge.match_cstate_le true mdl_cc_m8s mdl_cs_m8s.
Proof.
  unfold mdl_cs_m8s. apply mdl_match_cs_of.
  intros b _ H. rewrite (mdl_live1_one b H). exact mdl_valid_m8s.
Qed.
#[export] Hint Resolve mdl_match_m8s : specreview_sat.

Lemma mdl_match_m8s_cc : ModelCompCertBridge.match_cstate mdl_cc_m8s mdl_cs_m8s.
Proof. exact mdl_match_m8s. Qed.
#[export] Hint Resolve mdl_match_m8s_cc : specreview_sat.

Lemma mdl_match_env_m8s : ModelCompCertBridge.match_env mdl_wenv8 mdl_cc_m8s mdl_cs_m8s.
Proof.
  apply (ModelCompCertBridge.match_env_same_perm mdl_wenv8 mdl_cc_m8 mdl_cc_m8s
           mdl_cs_m8 mdl_cs_m8s mdl_match_env_m8).
  - intros blk q k p. split.
    + intros H. eapply Mem.perm_store_2; [exact mdl_store_i64_eq | exact H].
    + intros H. eapply Mem.perm_store_1; [exact mdl_store_i64_eq | exact H].
  - intros b. reflexivity.
Qed.
#[export] Hint Resolve mdl_match_env_m8s : specreview_sat.

Lemma mdl_m8s_contents :
  PMap.get 1%positive (Mem.mem_contents mdl_cc_m8s) =
  Mem.setN (encode_val Mint64 (Vlong (Int64.repr 0))) 0
    (PMap.get 1%positive (Mem.mem_contents mdl_cc_m8)).
Proof. rewrite (Mem.store_mem_contents _ _ _ _ _ _ mdl_store_i64_eq). apply PMap.gss. Qed.

Lemma mdl_va_m8s : forall chunk p, size_chunk chunk <= 8 ->
  Mem.valid_access mdl_cc_m8s chunk 1%positive 0 p.
Proof.
  intros chunk p Hsz.
  eapply Mem.store_valid_access_1; [exact mdl_store_i64_eq | apply mdl_va_m8; exact Hsz].
Qed.

Lemma mdl_load_u16 : Mem.load Mint16unsigned mdl_cc_m8s (Z.to_pos 1) 0 = Some (Vint (Int.repr 0)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m8s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m8s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_u16 : specreview_sat.

Lemma mdl_load_s16 : Mem.load Mint16signed mdl_cc_m8s (Z.to_pos 1) 0 = Some (Vint (Int.repr 0)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m8s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m8s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_s16 : specreview_sat.

Lemma mdl_load_i32 : Mem.load Mint32 mdl_cc_m8s (Z.to_pos 1) 0 = Some (Vint (Int.repr 0)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m8s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m8s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_i32 : specreview_sat.

Lemma mdl_load_i64 : Mem.load Mint64 mdl_cc_m8s (Z.to_pos 1) 0 = Some (Vlong (Int64.repr 0)).
Proof.
  apply mdl_load_gen; [apply mdl_va_m8s; simpl; lia |].
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m8s_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve mdl_load_i64 : specreview_sat.

Lemma mdl_m8s_no_fragments :
  no_fragments (Mem.getN 8%nat 0 (PMap.get (Z.to_pos 1) (Mem.mem_contents mdl_cc_m8s))).
Proof.
  change (Z.to_pos 1) with 1%positive. rewrite mdl_m8s_contents.
  vm_compute. repeat constructor.
Qed.
#[export] Hint Resolve mdl_m8s_no_fragments : specreview_sat.

(** Keep the CompCert memory and concrete-state definitions opaque to all tactics (including
    [reflexivity], [discriminate], [congruence], and [eauto]) once their lemmas above are proved,
    so unification and conversion never unfold [Mem.store]/[Mem.storebytes]/[Mem.alloc]. *)
Global Opaque
  mdl_cc_m1 mdl_cc_m2s mdl_cc_m2b mdl_cc_m1u mdl_cc_mfrag mdl_cc_mfree0 mdl_cc_m8 mdl_cc_m8s
  mdl_cs_m0 mdl_cs_m1 mdl_cs_m2 mdl_cs_mfrag mdl_cs_m8 mdl_cs_m8s.
