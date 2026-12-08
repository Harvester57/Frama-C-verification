(** * CtApi: flat extractable operations of CilTransform_core

    Every [api_*] value is extracted to
    [extracted/cil_transform_core_rocq.ml]; [api_*_upstream] values are
    the faithful models of Frama-C 35.0~~dev used by the differential
    harness ([../diff/]), the others are the verified models.
    Environments are association lists (unknown variables have kind
    [int] and value [0]); external calls return the [n]-th value of an
    oracle list.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List.
From CilTransformVerified Require Import CtTypes CtLang CtLower CtUnroll CtUnrollAnnot CtSwitch CtInline
  CtSpecialFloat CtOneret CtMerge.
Import ListNotations.
Open Scope Z_scope.

Definition tenv_of (l : list (ident * ikind)) (y : ident) : ikind :=
  match find (fun p => Z.eqb (fst p) y) l with Some (_, k) => k | None => KInt end.

Definition mem_of (l : list (ident * Z)) : ident -> Z -> Z :=
  fun y o => if Z.eqb o 0 then match find (fun p => Z.eqb (fst p) y) l with Some (_, v) => v | None => 0 end else 0.

Definition oracle_of (orc : list Z) : ident -> nat -> list Z -> Z := fun _ n _ => nth n orc 0.

Definition kind_code (k : ikind) : Z :=
  match k with
  | KBool => 0 | KChar => 1 | KUChar => 2 | KShort => 3 | KUShort => 4
  | KInt => 5 | KUInt => 6 | KLong => 7 | KULong => 8
  | KBits sg w => 100 + 2 * Z.abs w + (if sg then 1 else 0)
  end.

(** Temporaries of kind [k] ([__tmp] of [cabs2cil.ml]). *)
Definition api_tmp (k : ikind) : ident := 1000000 + kind_code k.

Definition observe (st : state) (obs : list ident) : list Z := map (fun y => st_mem st y 0) obs.

(** ** CtTypes *)
Definition api_conv (k : ikind) (z : Z) : Z := conv k z.
Definition api_uac (k1 k2 : ikind) : ikind := uac k1 k2.
Definition api_binop_eval (o : binop) (k1 : ikind) (a : Z) (k2 : ikind) (b : Z) : option (Z * ikind) :=
  binop_eval o k1 a k2 b.

(** ** CtLang *)
Definition api_run (tenvl : list (ident * ikind)) (orc : list Z) (fuel : nat) (s : stmt)
  (init : list (ident * Z)) (obs : list ident) : option (outcome * list Z * list (ident * list Z)) :=
  match exec (tenv_of tenvl) (oracle_of orc) fuel s (mkState (mem_of init) []) with
  | Some (o, st) => Some (o, observe st obs, st_trace st)
  | None => None
  end.

(** ** CtLower *)
Definition api_asg_src (tenvl : list (ident * ikind)) (orc : list Z) (x : ident) (r : rhs)
  (init : list (ident * Z)) (obs : list ident) : option (list Z * list (ident * list Z)) :=
  match asg_src (tenv_of tenvl) (oracle_of orc) x r (mkState (mem_of init) []) with
  | Some st => Some (observe st obs, st_trace st)
  | None => None
  end.

Definition api_lower (tenvl : list (ident * ikind)) (x : ident) (r : rhs) : stmt :=
  low (tenv_of tenvl) api_tmp x [] r.
Definition api_lower_upstream (tenvl : list (ident * ikind)) (x : ident) (r : rhs) : stmt :=
  low_up (tenv_of tenvl) api_tmp x [] r.
Definition api_collapse (lv f : ikind) : bool := collapse_ok lv f.
Definition api_collapse_upstream (lv f : ikind) : bool := collapse_up lv f.

Definition api_asgop_src (tenvl : list (ident * ikind)) (o : binop) (x : ident) (e : pexpr)
  (init : list (ident * Z)) (obs : list ident) : option (list Z) :=
  match asgop_src (tenv_of tenvl) o x e (mkState (mem_of init) []) with
  | Some st => Some (observe st obs)
  | None => None
  end.
Definition api_lower_asgop (o : binop) (x : ident) (e : pexpr) : stmt := low_asgop o x e.

Definition api_postinc_src (tenvl : list (ident * ikind)) (y x : ident) (d : Z)
  (init : list (ident * Z)) (obs : list ident) : option (list Z) :=
  match postinc_src (tenv_of tenvl) y x d (mkState (mem_of init) []) with
  | Some st => Some (observe st obs)
  | None => None
  end.
Definition api_lower_postinc (tenvl : list (ident * ikind)) (y x : ident) (d : Z) : stmt :=
  low_postinc (tenv_of tenvl) api_tmp y x d.

(** ** CtUnroll / CtUnrollAnnot *)
Definition api_unroll (k : nat) (lb lc : label) (body : list item) : stmt := unroll k lb lc body.

Definition api_entry (trace : nat -> Z) (n k : nat) : Z := entry_fixed trace n k.
Definition api_entry_upstream (trace : nat -> Z) (n k : nat) : Z := entry_upstream trace n k.
Definition api_inv_obligations (i : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  inv_obligations_fixed i trace n len.
Definition api_inv_obligations_upstream (i : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  inv_obligations_upstream i trace n len.
Definition api_copy_name (scope : list name) (base k : Z) : name := copy_name_fixed scope base k.
Definition api_copy_name_upstream (scope : list name) (base k : Z) : name := copy_name_upstream scope base k.

Definition api_retarget (s : lab_state) (lid bid : Z) (copies : list Z) : lab_state :=
  retarget_fixed s lid bid copies.
Definition api_retarget_upstream (s : lab_state) (lid bid : Z) (copies : list Z) : lab_state :=
  retarget_upstream s lid bid copies.
Definition api_labelled (s : lab_state) : bool :=
  forallb (fun t => match labels_of_id s t with [] => false | _ => true end) (ls_gotos s).

(** ** CtSwitch *)
Definition api_dispatch (items : list (list slabel)) (v : Z) : option nat := dispatch_fixed items v.
Definition api_dispatch_upstream (items : list (list slabel)) (v : Z) : option nat := dispatch_upstream items v.

(** ** CtInline *)
Definition api_eval_pred (e : lenv) (p : apred) : bool := eval_p e p.
Definition api_inline_pred (l : Z) (p : apred) : apred := inline_fixed l p.
Definition api_inline_pred_upstream (l : Z) (p : apred) : apred := inline_upstream l p.
Definition api_inline_requires (l : Z) (reqs : list apred) : list apred := inline_req_fixed l reqs.
Definition api_inline_requires_upstream (l : Z) (reqs : list apred) : list apred := inline_req_upstream l reqs.

(** ** CtSpecialFloat *)
Definition api_sf (c : ctr) : ctr := sf_fixed c.
Definition api_sf_upstream (c : ctr) : ctr := sf_upstream c.
Definition api_sf_pre (c : ctr) (x : Z) : bool := pre c x.
Definition api_sf_allowed (c : ctr) (x : Z) (y : ident) : bool := allowed c x y.
Definition api_sf_no_special (c : ctr) (x : Z) : bool := no_special c x.

(** ** CtOneret *)
Definition api_oneret (r lret : Z) (s : stmt) : stmt := oneret_body r lret s.

(** ** CtMerge *)
Definition api_resolve_sep (p : list tu) (i : nat) (x : Z) : option Z := resolve_sep p i x.
Definition api_merge (p : list tu) : list (mname * option Z) := merge p.
Definition api_rename_ref (p : list tu) (i : nat) (x : Z) : mname := rename_ref p i x.
Definition api_lookup (m : list (mname * option Z)) (n : mname) : option Z := lookup m n.
Definition api_keep_closure (fuel : nat) (g : graph) (roots : list Z) : option (list Z) := keep_closure fuel g roots.
