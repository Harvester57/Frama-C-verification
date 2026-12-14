(** * KernelSpecApi: flat extractable operations of KernelSpec_core

    Every [api_*] operation is a verified model; every [api_*_upstream]
    operation is the faithful model of Frama-C 35.0~~dev (git 438c6df4c2)
    whose defects are refuted in [NegativeWitnesses]. The differential
    suite ([../diff/]) replays them against live Frama-C.

    Zero axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List QArith.
From KernelSpecVerified Require Import KernelSpecTypes PropertyConsolidation GhostNonInterference
  SpecPopulate ReducValue2Acsl.
Import ListNotations.
Open Scope Z_scope.

(* Property consolidation, report, call-site proxy *)
Definition api_local_status (es : list emission) : lstatus := local_status es.
Definition api_reduce (s : cstatus) : hstat := reduce s.
Definition api_merge (res : list (emission * hstat)) (l : lstatus) : cstatus := merge true res l.
Definition api_merge_upstream (res : list (emission * hstat)) (l : lstatus) : cstatus := merge false res l.
Definition api_consolidate (db : pdb) (p : Z) : cstatus := consolidate db p.
Definition api_consolidate_upstream (db : pdb) (order : list Z) (p : Z) : cstatus :=
  consolidate_upstream db order p.
Definition api_dump (s : cstatus) : rtext := dump s.
Definition api_classify (s : cstatus) (pend : list rcat) : rcat := classify_v s pend.
Definition api_classify_upstream (s : cstatus) (pend : list rcat) : rcat := classify_up s pend.
Definition api_rsev (c : rcat) : Z := rsev c.
Definition api_proxy (sites : list callsite) : cstatus := proxy_v sites.
Definition api_proxy_upstream (sites : list callsite) : cstatus := proxy_up sites.

(* Ghost code *)
Definition api_ghost_check (gi : ginfo) (fe : gfenv) (s : gstmt) : bool := ghost_check gi fe s.
Definition api_ghost_check_upstream (gi : ginfo) (fe : gfenv) (s : gstmt) : bool :=
  ghost_check_upstream gi fe s.
Definition api_ghost_check_term (gi : ginfo) (tfe : gtfenv) (s : gstmt) : bool :=
  ghost_check_term gi tfe s.
Definition api_ghost_exec (fe : gfenv) (fuel : nat) (s : gstmt) (m : gmem) : option gmem := gexec fe fuel s m.
Definition api_ghost_erase (s : gstmt) : gstmt := erase s.
Definition api_ghost_eval (m : gmem) (e : gexpr) : Z := geval m e.
Definition api_ghost_agree_on (gi : ginfo) (locs : list Z) (m1 m2 : gmem) : bool :=
  forallb (fun l => gi_ghost gi l || Z.eqb (m1 l) (m2 l)) locs.

(* Generated contracts *)
Definition api_infer_assigns (pr : proto) : aclause := infer_v pr.
Definition api_infer_assigns_upstream (pr : proto) : aclause := infer_up pr.
Definition api_populate_assigns (m : gmode) (has_body : bool) (pr : proto) : aclause :=
  populate_assigns_v m has_body pr.
Definition api_populate_assigns_upstream (m : gmode) (has_body : bool) (pr : proto) : aclause :=
  populate_assigns_up m has_body pr.
Definition api_populate_allocates (m : gmode) (has_body : bool) : option (list aloc) :=
  populate_allocates_v m has_body.
Definition api_populate_allocates_upstream (m : gmode) (has_body : bool) : option (list aloc) :=
  populate_allocates_up m has_body.
Definition api_covers (c : aclause) (l : aloc) : bool := covers c l.
Definition api_asm_assigns (a : asm_stmt) : list asmloc := asm_assigns_v a.
Definition api_asm_assigns_upstream (a : asm_stmt) : list asmloc := asm_assigns_up a.
Definition api_asm_covers (ls : list asmloc) (l : asmloc) : bool := asm_covers ls l.

(* Reduc *)
Definition api_value2acsl (a : ival) : apred := value2acsl_v a.
Definition api_value2acsl_upstream (a : ival) : apred := value2acsl_up a.
Definition api_eval_pred (p : apred) (v : cval) : bool := eval_pred p v.
Definition api_in_gamma (a : ival) (v : cval) : bool := in_gamma a v.
Definition api_ext_bits (bits : Z) : ext := ext_bits bits.
Definition api_q12 (q : Q) : Q := q12 q.
