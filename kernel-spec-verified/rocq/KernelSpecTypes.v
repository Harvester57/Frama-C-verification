(** * KernelSpecTypes: shared vocabulary of KernelSpec_core

    Faithful abstract syntax of the four Frama-C 35.0~~dev (git 438c6df4c2)
    kernel subsystems modelled in this stage:
    - the property-status lattice of
      [src/kernel/services/ast_data/property_status.mli] (emitted statuses,
      local statuses, consolidated statuses) and the report categories of
      [plugins/report/src/{dump,classify}.ml];
    - a ghost-tagged imperative language for
      [src/kernel/internals/typing/ghost_{accesses,cfg}.ml];
    - C prototypes, assigns locations and inline-asm operands for
      [src/kernel/internals/typing/{populate_spec,infer_assigns,asm_contracts}.ml];
    - Eva abstract values and the ACSL predicates of
      [plugins/reduc/src/value2acsl.ml].

    Zero axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List QArith.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Property statuses                                                      *)
(* ========================================================================= *)

(** Statuses an emitter can emit ([Property_status.emitted_status]). *)
Inductive emitted : Type :=
  | ETrue
  | EFalseIfReach
  | EFalseAndReach
  | EDontKnow.

(** One emission: emitter, status and the properties it depends on. *)
Record emission : Type := mkEm {
  em_emitter : Z;
  em_status : emitted;
  em_hyps : list Z
}.

(** Property kinds relevant to consolidation ([property_kind], ml:349):
    [admit] annotations and the unverifiable clauses of functions without
    body are considered valid; [check] annotations are ordinary for the
    kernel (plugins never use them as hypotheses). *)
Inductive pkind : Type :=
  | KNormal
  | KAdmitted
  | KCheck
  | KUnverifiable.

(** Consolidated statuses ([Property_status.Consolidation.consolidated_status]). *)
Inductive cstatus : Type :=
  | CNeverTried
  | CConsideredValid
  | CValid
  | CValidUnderHyp
  | CUnknown
  | CInvalid
  | CInvalidUnderHyp
  | CInvalidButDead
  | CValidButDead
  | CUnknownButDead
  | CInconsistent.

(** Local status of a property ([Local.t]): no emission, the best emitted
    status with the emitters that emitted it, or a local conflict (some
    emitter says [True], another one [False*]). *)
Inductive lstatus : Type :=
  | LNeverTried
  | LBest (s : emitted) (ems : list emission)
  | LInconsistent (valid : list emission) (invalid : list emission).

(** Status of a hypothesis once reduced ([reduce_hypothesis_status]). *)
Inductive hstat : Type := HValid | HUnknown | HInvalid | HDead.

(** Status of the hypotheses of all emitters ([compute_deps_status]):
    the emitters whose hypotheses are all valid, unknown, invalid
    ([Invalid_but_dead]) or a conflict between the last two. *)
Inductive hyps_status : Type :=
  | HSValid (es : list Z)
  | HSUnknown
  | HSInvalid
  | HSInconsistent.

(** A property database: kind and emissions of every property. *)
Record pentry : Type := mkPE {
  pe_id : Z;
  pe_kind : pkind;
  pe_ems : list emission
}.
Definition pdb := list pentry.

Fixpoint db_find (db : pdb) (p : Z) : option pentry :=
  match db with
  | [] => None
  | e :: r => if Z.eqb (pe_id e) p then Some e else db_find r p
  end.

Definition db_kind (db : pdb) (p : Z) : pkind :=
  match db_find db p with Some e => pe_kind e | None => KNormal end.

Definition db_ems (db : pdb) (p : Z) : list emission :=
  match db_find db p with Some e => pe_ems e | None => [] end.

(** Report categories: text report ([dump.ml:60-77]) and classification
    ([classify.ml:381-390]). *)
Inductive rtext : Type :=
  | TDash | TExtern | TValid | TBug | TPartial | TAlarm | TDead | TUnsound.

Inductive rcat : Type := RProved | RPending | RSkip | RReview | RInvalid.

Definition rsev (c : rcat) : Z :=
  match c with RProved => 0 | RSkip => 1 | RPending => 2 | RReview => 3 | RInvalid => 4 end.

(** A call site of a function with a precondition ([Statuses_by_call]):
    direct or through a function pointer, with the status of the
    precondition instance at that site. *)
Record callsite : Type := mkCs {
  cs_direct : bool;
  cs_status : cstatus
}.

(* ========================================================================= *)
(* 2. Ghost-tagged language                                                  *)
(* ========================================================================= *)

(** Memory: every location holds an integer; pointers are locations. *)
Definition gmem := Z -> Z.

(** Static information: ghost flag of every location ([vghost]), whether a
    location is a pointer variable, and the ghost flag of its pointee
    ([int \ghost *] versus [int *]). *)
Record ginfo : Type := mkGI {
  gi_ghost : Z -> bool;
  gi_ptr : Z -> bool;
  gi_pghost : Z -> bool
}.

Inductive gexpr : Type :=
  | GConst (z : Z)
  | GVar (x : Z)
  | GDeref (p : Z)
  | GAdd (a b : gexpr).

Inductive glval : Type :=
  | LVar (x : Z)
  | LDeref (p : Z).

(** Instructions: assignment, address-of into a pointer variable, a call to
    a compiler builtin writing through its argument ([__builtin_memset]),
    an inline-asm statement with one output, and a call to a ghost
    function. *)
Inductive ginstr : Type :=
  | ISet (lv : glval) (e : gexpr)
  | IAddr (p : Z) (x : Z)
  | IBuiltin (lv : glval) (e : gexpr)
  | IAsm (lv : glval) (e : gexpr)
  | ICall (f : Z).

Inductive gstmt : Type :=
  | SSkip
  | SInstr (i : ginstr)
  | SGhost (s : gstmt)
  | SSeq (s1 s2 : gstmt)
  | SIf (e : gexpr) (s1 s2 : gstmt)
  | SWhile (e : gexpr) (s : gstmt)
  | SWhileVar (vid : Z) (e : gexpr) (s : gstmt).

(** Ghost functions: identifier and body. *)
Definition gfenv := list (Z * gstmt).

Fixpoint gf_find (fe : gfenv) (f : Z) : option gstmt :=
  match fe with
  | [] => None
  | (g, b) :: r => if Z.eqb g f then Some b else gf_find r f
  end.

(** Termination-annotated ghost function entry: identifier, body, whether
    an ACSL [decreases] clause is present, and whether the [terminates]
    clause is compatible with unconditional termination (omitted or
    trivially [\true], and not [noreturn]). *)
Record gfun_term : Type := mkGFT {
  gft_id : Z;
  gft_body : gstmt;
  gft_has_decreases : bool;
  gft_terminates_ok : bool
}.
Definition gtfenv := list gfun_term.

Fixpoint gtf_find (tfe : gtfenv) (f : Z) : option gfun_term :=
  match tfe with
  | [] => None
  | e :: r => if Z.eqb (gft_id e) f then Some e else gtf_find r f
  end.

Definition gtf_to_gfenv (tfe : gtfenv) : gfenv :=
  map (fun e => (gft_id e, gft_body e)) tfe.

(* ========================================================================= *)
(* 3. Prototypes, assigns locations, inline asm                              *)
(* ========================================================================= *)

(** C types as seen by [Infer_assigns.from_prototype_vi]; a structure is
    described by whether one of its fields (at any depth) is a pointer. *)
Inductive cty : Type :=
  | CInt
  | CChar
  | CVoid
  | CPtr (cst : bool) (t : cty)
  | CStruct (ptr_fields : bool).

(** A prototype: named formals (anonymous formals are dropped upstream) and
    variadicity. *)
Record proto : Type := mkProto {
  pr_params : list cty;
  pr_variadic : bool
}.

(** Assignable location classes of a function given only its prototype:
    - [ADeref i d]: every object (any offset) reached from formal [i]
      after [d] dereferences ([p[..]], [p[..][..]], ...);
    - [AElem i]: the single object [*p] (upstream clause for [T *]);
    - [ARange i]: the byte range [*(p + (0 ..))] (upstream clause for
      [char *] / [void *]), which covers [ADeref i 1];
    - [AField i d]: memory reached through a pointer field of a structure
      reached from formal [i] after [d] dereferences;
    - [AVarargs]: memory reached through variadic arguments;
    - [AGlobals]: global variables;
    - [AAll]: everything ([WritesAny]). *)
Inductive aloc : Type :=
  | ADeref (i : nat) (d : nat)
  | AElem (i : nat)
  | ARange (i : nat)
  | AField (i : nat) (d : nat)
  | AVarargs
  | AGlobals
  | AAll.

(** Generated [assigns] clause: [None] = no clause generated ([WritesAny]
    by default), [Some l] = [assigns l] ([Some []] = [assigns \nothing]). *)
Definition aclause := option (list aloc).

(** Generation modes ([-generated-spec-mode]). *)
Inductive gmode : Type := GMAcsl | GMFramac | GMSafe.

(** An inline-asm input operand: a pointer-typed expression ([ "r"(p) ]),
    the address of an object ([ "r"(&x) ]) or a scalar. *)
Inductive asm_in : Type :=
  | AInPtr (i : nat)
  | AInAddrOf (x : nat)
  | AInScalar.

Record asm_stmt : Type := mkAsm {
  asm_outs : list nat;
  asm_ins : list asm_in;
  asm_memory : bool
}.

(** Abstract written locations of an asm statement: output object, object
    reached through a pointer input or the address of an object, all
    memory. *)
Inductive asmloc : Type :=
  | ALObj (x : nat)
  | ALThrough (i : nat)
  | ALAll.

(* ========================================================================= *)
(* 4. Eva values and ACSL predicates (Reduc)                                 *)
(* ========================================================================= *)

(** Concrete C values: integers and IEEE-754 doubles given by their 64
    bits ([Fval] / [Floats.float]). *)
Inductive cval : Type :=
  | VZ (z : Z)
  | VF (bits : Z).

(** Abstract values ([Ival]): small sets, bounded intervals with congruence
    [rem mod modu] ([modu = 1]: no congruence), float intervals (bounds as
    64-bit patterns) with a NaN flag, optionally-bounded integer intervals
    with congruence, empty/NaN-only float sets, and the empty integer set. *)
Inductive ival : Type :=
  | ISmall (l : list Z)
  | IItv (lo hi : Z) (rem modu : Z)
  | IFloat (lo hi : Z) (nan : bool)
  | IItvOpt (lo hi : option Z) (rem modu : Z)
  | IFloatEmpty (nan : bool)
  | IEmpty.

(** ACSL predicates over one C term [t] (the annotated lvalue). Bounds are
    exact rationals (the value of the real literal as read by WP). *)
Inductive apred : Type :=
  | PTrue
  | PFalse
  | PAnd (a b : apred)
  | POr (a b : apred)
  | PEqZ (z : Z)
  | PGeZ (z : Z)
  | PLeZ (z : Z)
  | PTruncModEq (m r : Z)
  | PFloorModEq (m r : Z)
  | PGeQ (q : Q)
  | PLeQ (q : Q)
  | PIsNaN.
