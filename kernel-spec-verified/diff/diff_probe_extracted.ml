(* Parts D (model side) and E: native harness over the extracted
   Kernel_spec_core_rocq.

   Part E (always):
   - replays every record of the Part A C99 oracle (FLT / F32 / MOD /
     GHOST) through api_ext_bits, api_q12, api_eval_pred and
     api_ghost_exec / api_ghost_erase;
   - pins the concrete values of the negative witnesses
     (NegativeWitnesses.v companions);
   - runs seeded randomized property sweeps: consolidation soundness over
     every sound truth assignment of random dependency graphs, refinement
     of the upstream model on acyclic graphs without False emissions,
     callsite proxy, report classification, ghost erasure agreement,
     generated assigns and asm frames, value2acsl soundness on random
     gamma members;
   - exercises every exported operation (counted at call time);
   - runs 8 intentional mutants that the sweeps above must all catch.

   Model side of Parts B, C and D (when DIFF_MODEL_IN is set): evaluates
   the upstream and verified models on the inputs dumped from live
   Frama-C (dependency graphs with the hypotheses the kernel stored, query
   orders, float bit patterns, prototypes, asm statements, ghost programs)
   and writes DIFF_MODEL_OUT for diff_driver.py to compare.

   Environment: DIFF_SEED, DIFF_ORACLE_FILE, DIFF_EXTRACTED_OUT,
   DIFF_MODEL_IN, DIFF_MODEL_OUT. *)

module K = Kernel_spec_core_rocq
module J = Yojson.Safe
module Zarith_z = Z
open K

(* the extracted module defines its own Z, Int64 and Float: restore Stdlib's *)
module Z = Zarith_z
module Int64 = Stdlib.Int64
module Float = Stdlib.Float

let z = Z.of_int
let zs = Z.of_string
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let () = Random.init (seed + 5)

let checks = ref 0
let failures = ref []
let check name ok =
  incr checks;
  if not ok then failures := name :: !failures

(* ------------------------------------------------------------------------- *)
(* Exported operations, counted when they are called                         *)
(* ------------------------------------------------------------------------- *)

let ops_declared = [
  "api_local_status"; "api_reduce"; "api_merge"; "api_merge_upstream"; "api_consolidate";
  "api_consolidate_upstream"; "api_dump"; "api_classify"; "api_classify_upstream"; "api_rsev";
  "api_proxy"; "api_proxy_upstream"; "api_ghost_check"; "api_ghost_check_upstream";
  "api_ghost_check_term";
  "api_ghost_exec"; "api_ghost_erase"; "api_ghost_eval"; "api_ghost_agree_on";
  "api_infer_assigns"; "api_infer_assigns_upstream"; "api_populate_assigns";
  "api_populate_assigns_upstream"; "api_populate_allocates"; "api_populate_allocates_upstream";
  "api_covers"; "api_asm_assigns"; "api_asm_assigns_upstream"; "api_asm_covers";
  "api_value2acsl"; "api_value2acsl_upstream"; "api_eval_pred"; "api_in_gamma";
  "api_ext_bits"; "api_q12" ]

let calls = Hashtbl.create 64
let hit n = Hashtbl.replace calls n (1 + try Hashtbl.find calls n with Not_found -> 0)

let api_local_status a = hit "api_local_status"; K.api_local_status a
let api_reduce a = hit "api_reduce"; K.api_reduce a
let api_merge a b = hit "api_merge"; K.api_merge a b
let api_merge_upstream a b = hit "api_merge_upstream"; K.api_merge_upstream a b
let api_consolidate a b = hit "api_consolidate"; K.api_consolidate a b
let api_consolidate_upstream a b c = hit "api_consolidate_upstream"; K.api_consolidate_upstream a b c
let api_dump a = hit "api_dump"; K.api_dump a
let api_classify a b = hit "api_classify"; K.api_classify a b
let api_classify_upstream a b = hit "api_classify_upstream"; K.api_classify_upstream a b
let api_rsev a = hit "api_rsev"; K.api_rsev a
let api_proxy a = hit "api_proxy"; K.api_proxy a
let api_proxy_upstream a = hit "api_proxy_upstream"; K.api_proxy_upstream a
let api_ghost_check a b c = hit "api_ghost_check"; K.api_ghost_check a b c
let api_ghost_check_upstream a b c = hit "api_ghost_check_upstream"; K.api_ghost_check_upstream a b c
let api_ghost_check_term a b c = hit "api_ghost_check_term"; K.api_ghost_check_term a b c
let api_ghost_exec a b c d = hit "api_ghost_exec"; K.api_ghost_exec a b c d
let api_ghost_erase a = hit "api_ghost_erase"; K.api_ghost_erase a
let api_ghost_eval a b = hit "api_ghost_eval"; K.api_ghost_eval a b
let api_ghost_agree_on a b c d = hit "api_ghost_agree_on"; K.api_ghost_agree_on a b c d
let api_infer_assigns a = hit "api_infer_assigns"; K.api_infer_assigns a
let api_infer_assigns_upstream a = hit "api_infer_assigns_upstream"; K.api_infer_assigns_upstream a
let api_populate_assigns a b c = hit "api_populate_assigns"; K.api_populate_assigns a b c
let api_populate_assigns_upstream a b c =
  hit "api_populate_assigns_upstream"; K.api_populate_assigns_upstream a b c
let api_populate_allocates a b = hit "api_populate_allocates"; K.api_populate_allocates a b
let api_populate_allocates_upstream a b =
  hit "api_populate_allocates_upstream"; K.api_populate_allocates_upstream a b
let api_covers a b = hit "api_covers"; K.api_covers a b
let api_asm_assigns a = hit "api_asm_assigns"; K.api_asm_assigns a
let api_asm_assigns_upstream a = hit "api_asm_assigns_upstream"; K.api_asm_assigns_upstream a
let api_asm_covers a b = hit "api_asm_covers"; K.api_asm_covers a b
let api_value2acsl a = hit "api_value2acsl"; K.api_value2acsl a
let api_value2acsl_upstream a = hit "api_value2acsl_upstream"; K.api_value2acsl_upstream a
let api_eval_pred a b = hit "api_eval_pred"; K.api_eval_pred a b
let api_in_gamma a b = hit "api_in_gamma"; K.api_in_gamma a b
let api_ext_bits a = hit "api_ext_bits"; K.api_ext_bits a
let api_q12 a = hit "api_q12"; K.api_q12 a

(* ------------------------------------------------------------------------- *)
(* Printing                                                                  *)
(* ------------------------------------------------------------------------- *)

let cstatus_name = function
  | CNeverTried -> "CNeverTried" | CConsideredValid -> "CConsideredValid" | CValid -> "CValid"
  | CValidUnderHyp -> "CValidUnderHyp" | CUnknown -> "CUnknown" | CInvalid -> "CInvalid"
  | CInvalidUnderHyp -> "CInvalidUnderHyp" | CInvalidButDead -> "CInvalidButDead"
  | CValidButDead -> "CValidButDead" | CUnknownButDead -> "CUnknownButDead"
  | CInconsistent -> "CInconsistent"

let all_cstatus = [ CNeverTried; CConsideredValid; CValid; CValidUnderHyp; CUnknown; CInvalid;
                    CInvalidUnderHyp; CInvalidButDead; CValidButDead; CUnknownButDead; CInconsistent ]

let q_str (x : q) =
  let g = Z.gcd x.qnum x.qden in
  let n = Z.div x.qnum g and d = Z.div x.qden g in
  let n, d = if Z.sign d < 0 then Z.neg n, Z.neg d else n, d in
  Z.to_string n ^ "/" ^ Z.to_string d

let rec pred_json = function
  | PTrue -> `List [ `String "true" ]
  | PFalse -> `List [ `String "false" ]
  | PAnd (a, b) -> `List [ `String "and"; pred_json a; pred_json b ]
  | POr (a, b) -> `List [ `String "or"; pred_json a; pred_json b ]
  | PEqZ k -> `List [ `String "eqz"; `String (Z.to_string k) ]
  | PGeZ k -> `List [ `String "gez"; `String (Z.to_string k) ]
  | PLeZ k -> `List [ `String "lez"; `String (Z.to_string k) ]
  | PTruncModEq (m, r) -> `List [ `String "tmod"; `String (Z.to_string m); `String (Z.to_string r) ]
  | PFloorModEq (m, r) -> `List [ `String "fmod"; `String (Z.to_string m); `String (Z.to_string r) ]
  | PGeQ x -> `List [ `String "geq"; `String (q_str x) ]
  | PLeQ x -> `List [ `String "leq"; `String (q_str x) ]
  | PIsNaN -> `List [ `String "isnan" ]

let aloc_str = function
  | ADeref (i, d) -> Printf.sprintf "deref:%d:%d" i d
  | AElem i -> Printf.sprintf "elem:%d" i
  | ARange i -> Printf.sprintf "range:%d" i
  | AField (i, d) -> Printf.sprintf "field:%d:%d" i d
  | AVarargs -> "varargs"
  | AGlobals -> "globals"
  | AAll -> "all"

let clause_json = function
  | None -> `String "ANY"
  | Some l -> `List (List.map (fun a -> `String (aloc_str a)) l)

let asmloc_str = function
  | ALObj x -> Printf.sprintf "obj:%d" x
  | ALThrough k -> Printf.sprintf "through:%d" k
  | ALAll -> "all"

(* ------------------------------------------------------------------------- *)
(* Exact rationals of printed numbers                                         *)
(* ------------------------------------------------------------------------- *)

let qmk n d = { qnum = n; qden = d }
let qeq a b = Z.equal (Z.mul a.qnum b.qden) (Z.mul b.qnum a.qden)

let int_of_exp e =
  if e <> "" && e.[0] = '+' then int_of_string (String.sub e 1 (String.length e - 1)) else int_of_string e

(* decimal literal "[-]ddd[.ddd][e[+-]dd]" as an exact rational *)
let q_of_decimal s =
  let s = String.trim s in
  let neg, s = if s <> "" && s.[0] = '-' then true, String.sub s 1 (String.length s - 1) else false, s in
  let mant, ex =
    match String.index_opt (String.lowercase_ascii s) 'e' with
    | Some i -> String.sub s 0 i, int_of_exp (String.sub s (i + 1) (String.length s - i - 1))
    | None -> s, 0
  in
  let ip, fp =
    match String.index_opt mant '.' with
    | Some i -> String.sub mant 0 i, String.sub mant (i + 1) (String.length mant - i - 1)
    | None -> mant, ""
  in
  let digits = (if ip = "" then "0" else ip) ^ fp in
  let n = Z.of_string digits in
  let e = ex - String.length fp in
  let n = if neg then Z.neg n else n in
  if e >= 0 then qmk (Z.mul n (Z.pow (z 10) e)) Z.one else qmk n (Z.pow (z 10) (-e))

(* C99 "%a" output of a finite double, e.g. -0x1.5555555555555p-2 *)
let q_of_hex s =
  let s = String.trim s in
  let neg, s = if s.[0] = '-' then true, String.sub s 1 (String.length s - 1) else false, s in
  let s = String.sub s 2 (String.length s - 2) in
  let pi = String.index s 'p' in
  let mant = String.sub s 0 pi and ex = int_of_exp (String.sub s (pi + 1) (String.length s - pi - 1)) in
  let ip, fp =
    match String.index_opt mant '.' with
    | Some i -> String.sub mant 0 i, String.sub mant (i + 1) (String.length mant - i - 1)
    | None -> mant, ""
  in
  let n = Z.of_string_base 16 (ip ^ fp) in
  let e = ex - (4 * String.length fp) in
  let n = if neg then Z.neg n else n in
  if e >= 0 then qmk (Z.shift_left n e) Z.one else qmk n (Z.shift_left Z.one (-e))

let bits_of_float f =
  let b = Int64.bits_of_float f in
  let zb = Z.of_int64 b in
  if Z.sign zb < 0 then Z.add zb (Z.shift_left Z.one 64) else zb

let fin_q bits = match api_ext_bits bits with XFin x -> Some x | _ -> None

(* ------------------------------------------------------------------------- *)
(* 1. Negative-witness companions (NegativeWitnesses.v)                      *)
(* ------------------------------------------------------------------------- *)

let em e s hyps = { em_emitter = z e; em_status = s; em_hyps = List.map z hyps }
let pe id k ems = { pe_id = z id; pe_kind = k; pe_ems = ems }

let db_cycle = [ pe 1 KNormal [ em 10 ETrue [ 4; 3 ] ]; pe 4 KNormal [ em 10 ETrue [ 1 ] ]; pe 3 KNormal [] ]
let db_conflict = [ pe 1 KNormal [ em 1 ETrue [ 2 ]; em 2 EFalseAndReach [] ]; pe 2 KNormal [] ]
let db_conflict_sym = [ pe 1 KNormal [ em 1 ETrue []; em 2 EFalseAndReach [ 2 ] ]; pe 2 KNormal [] ]
let bits_one = zs "4607182418800017408"
let bits_quarter = zs "4598175219545276416"
let bits_third = zs "4599676419421066581"
let bits_1e308 = zs "9214871658872686752"
let bits_nan = zs "9221120237041090560"

let gi_of gh ptr pg = { gi_ghost = gh; gi_ptr = ptr; gi_pghost = pg }
let gi_x = gi_of (fun l -> Z.equal l (z 2)) (fun _ -> false) (fun _ -> false)
let m0 : gmem = fun _ -> Z.zero

let () =
  check "w cycle order [1] gives Valid" (api_consolidate_upstream db_cycle [ z 1 ] (z 4) = CValid);
  check "w cycle order [] gives ValidUnderHyp" (api_consolidate_upstream db_cycle [] (z 4) = CValidUnderHyp);
  check "w cycle verified 4" (api_consolidate db_cycle (z 4) = CValidUnderHyp);
  check "w cycle verified 1" (api_consolidate db_cycle (z 1) = CValidUnderHyp);
  check "w classify up" (api_classify_upstream CInvalidUnderHyp [ RSkip ] = RSkip);
  check "w classify v" (api_classify CInvalidUnderHyp [ RSkip ] = RInvalid);
  check "w classify unknown" (api_classify_upstream CUnknown [] = RReview);
  let sites = [ { cs_direct = true; cs_status = CValid }; { cs_direct = false; cs_status = CUnknown } ] in
  check "w proxy up" (api_proxy_upstream sites = CValid);
  check "w proxy v" (api_proxy sites = CUnknown);
  check "w proxy empty up" (api_proxy_upstream [] = CValid);
  check "w proxy empty v" (api_proxy [] = CUnknown);
  check "w conflict up" (api_consolidate_upstream db_conflict [] (z 1) = CInvalidButDead);
  check "w conflict v" (api_consolidate db_conflict (z 1) = CInvalid);
  check "w conflict sym up" (api_consolidate_upstream db_conflict_sym [] (z 1) = CValidButDead);
  check "w conflict sym up dump" (api_dump (api_consolidate_upstream db_conflict_sym [] (z 1)) = TDead);
  check "w conflict sym v" (api_consolidate db_conflict_sym (z 1) = CValid);
  check "w conflict sym v dump" (api_dump (api_consolidate db_conflict_sym (z 1)) = TValid);
  check "w conflict dump" (api_dump CInvalidButDead = TDead);
  let prog_builtin = SGhost (SInstr (IBuiltin (LVar (z 1), GConst (z 1)))) in
  check "w builtin up accepts" (api_ghost_check_upstream gi_x [] prog_builtin);
  check "w builtin v rejects" (not (api_ghost_check gi_x [] prog_builtin));
  check "w ghost write rejected" (not (api_ghost_check_upstream gi_x [] (SGhost (SInstr (ISet (LVar (z 1), GConst (z 1)))))));
  check "w builtin ghost target ok" (api_ghost_check gi_x [] (SGhost (SInstr (IBuiltin (LVar (z 2), GConst (z 1))))));
  let fe_spin = [ (z 7, SWhile (GConst Z.one, SSkip)) ] in
  let prog_spin = SGhost (SInstr (ICall (z 7))) in
  check "w spin up accepts" (api_ghost_check_upstream gi_x fe_spin prog_spin);
  check "w spin v rejects" (not (api_ghost_check gi_x fe_spin prog_spin));
  check "w spin diverges" (api_ghost_exec fe_spin 50 prog_spin m0 = None);
  check "w spin erased terminates" (api_ghost_exec fe_spin 50 (api_ghost_erase prog_spin) m0 <> None);
  let tfe_spin = [ { gft_id = z 7; gft_body = SWhile (GConst Z.one, SSkip); gft_has_decreases = false; gft_terminates_ok = true } ] in
  let tfe_unann_rec = [ { gft_id = z 8; gft_body = SInstr (ICall (z 8)); gft_has_decreases = false; gft_terminates_ok = true } ] in
  let tfe_unann_mut = [
    { gft_id = z 8; gft_body = SInstr (ICall (z 9)); gft_has_decreases = true; gft_terminates_ok = true };
    { gft_id = z 9; gft_body = SInstr (ICall (z 8)); gft_has_decreases = false; gft_terminates_ok = true };
  ] in
  let tfe_verker = [
    { gft_id = z 10; gft_body = SWhileVar (z 1, GVar (z 2), SInstr (ISet (LVar (z 2), GConst Z.zero))); gft_has_decreases = false; gft_terminates_ok = true };
    { gft_id = z 11; gft_body = SIf (GVar (z 2), SSeq (SInstr (ISet (LVar (z 2), GConst Z.zero)), SInstr (ICall (z 11))), SSkip); gft_has_decreases = true; gft_terminates_ok = true };
    { gft_id = z 12; gft_body = SSeq (SInstr (ICall (z 10)), SInstr (ICall (z 11))); gft_has_decreases = false; gft_terminates_ok = true };
  ] in
  check "w term spin rejects" (not (api_ghost_check_term gi_x tfe_spin prog_spin));
  check "w term unann rec rejects" (not (api_ghost_check_term gi_x tfe_unann_rec (SGhost (SInstr (ICall (z 8))))));
  check "w term unann mutual rejects" (not (api_ghost_check_term gi_x tfe_unann_mut (SGhost (SInstr (ICall (z 8))))));
  check "w term verker accepts" (api_ghost_check_term gi_x tfe_verker (SGhost (SInstr (ICall (z 12)))));
  check "w nan up false" (api_value2acsl_upstream (IFloat (bits_one, bits_one, true)) = PFalse);
  check "w nan in gamma" (api_in_gamma (IFloat (bits_one, bits_one, true)) (VF bits_nan));
  check "w nan v holds" (api_eval_pred (api_value2acsl (IFloat (bits_one, bits_one, true))) (VF bits_nan));
  check "w third up refuted"
    (not (api_eval_pred (api_value2acsl_upstream (IFloat (bits_quarter, bits_third, false))) (VF bits_third)));
  (match fin_q bits_third with
   | Some x -> check "w q12 third" (qeq (api_q12 x) (qmk (zs "333333333333") (zs "1000000000000")))
   | None -> check "w q12 third" false);
  (match fin_q bits_1e308 with
   | Some x -> check "w q12 1e308" (qeq (api_q12 x) (qmk (Z.pow (z 10) 308) Z.one))
   | None -> check "w q12 1e308" false);
  check "w 1e308 up refuted"
    (not (api_eval_pred (api_value2acsl_upstream (IFloat (bits_1e308, bits_1e308, false))) (VF bits_1e308)));
  check "w congruence up refuted"
    (not (api_eval_pred (api_value2acsl_upstream (IItv (z (-399), z 397, z 1, z 4))) (VZ (z (-399)))));
  check "w congruence v holds" (api_eval_pred (api_value2acsl (IItv (z (-399), z 397, z 1, z 4))) (VZ (z (-399))));
  let pp = { pr_params = [ CPtr (false, CPtr (false, CInt)) ]; pr_variadic = false } in
  check "w infer pp up" (api_infer_assigns_upstream pp = Some []);
  check "w infer pp v covers **pp" (api_covers (api_infer_assigns pp) (ADeref (0, 2)));
  check "w infer var up" (api_infer_assigns_upstream { pr_params = [ CInt ]; pr_variadic = true } = Some []);
  check "w infer struct up"
    (api_infer_assigns_upstream { pr_params = [ CPtr (false, CStruct true) ]; pr_variadic = false } = Some [ AElem 0 ]);
  check "w infer void up"
    (api_infer_assigns_upstream { pr_params = [ CPtr (false, CVoid) ]; pr_variadic = false } = Some [ ARange 0 ]);
  let a = { asm_outs = []; asm_ins = [ AInAddrOf 0 ]; asm_memory = true } in
  check "w asm up nothing" (api_asm_assigns_upstream a = []);
  check "w asm v all" (api_asm_covers (api_asm_assigns a) (ALObj 0));
  check "w allocates up" (api_populate_allocates_upstream GMFramac false = Some []);
  check "w allocates v" (api_populate_allocates GMFramac false = None)

(* ------------------------------------------------------------------------- *)
(* 2. Oracle replay (Part A records)                                         *)
(* ------------------------------------------------------------------------- *)

let oracle_records = ref 0

(* Tiny ghost programs shared with c99_kernel_spec_oracle.c (GHOST records).
   Locations: 1 = x (non-ghost), 2 = y (non-ghost), 3 = g (ghost),
   4 = p (non-ghost pointer to int), 5 = gp (ghost pointer to int), 6 = gq
   (ghost pointer to ghost int). *)
let gi6 =
  gi_of (fun l -> List.exists (Z.equal l) [ z 3; z 5; z 6 ])
    (fun l -> List.exists (Z.equal l) [ z 4; z 5; z 6 ])
    (fun l -> Z.equal l (z 6))

let mem_of l : gmem = fun x -> match List.find_opt (fun (k, _) -> Z.equal k x) l with Some (_, v) -> v | None -> Z.zero
let init6 = mem_of [ (z 1, z 5); (z 2, z 7); (z 3, z 0); (z 4, z 1); (z 5, z 2); (z 6, z 3) ]
let sv x = LVar (z x)
let v x = GVar (z x)
let c n = GConst (z n)
let seqs l = List.fold_right (fun a b -> if b = SSkip then a else SSeq (a, b)) l SSkip

let ghost_progs = [
  (* legal: ghost reads non-ghost state, writes ghost state *)
  ("legal", seqs [ SGhost (SInstr (ISet (sv 3, GAdd (v 1, v 2)))); SInstr (ISet (sv 1, GAdd (v 1, c 1))) ]);
  (* legal: ghost conditional and ghost pointer to ghost *)
  ("legal_ptr", seqs [ SGhost (SIf (v 1, SInstr (ISet (LDeref (z 6), c 9)), SSkip)); SInstr (ISet (LDeref (z 4), c 3)) ]);
  (* builtin write to non-ghost memory from ghost code *)
  ("builtin", seqs [ SGhost (SInstr (IBuiltin (sv 1, c 0))); SInstr (ISet (sv 2, GAdd (v 1, c 1))) ]);
  (* ghost asm output into non-ghost memory *)
  ("asm", seqs [ SGhost (SInstr (IAsm (sv 2, c 4))); SInstr (ISet (sv 1, v 2)) ]);
]

let ng_state m = List.map (fun l -> Z.to_string (m (z l))) [ 1; 2 ]

let replay_oracle file =
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | [ "FLT"; bits; hex; lit ] ->
         incr oracle_records;
         let b = zs bits in
         (match fin_q b with
          | Some x ->
            check ("FLT ext_bits " ^ bits) (qeq x (q_of_hex hex));
            check ("FLT q12 " ^ bits) (qeq (api_q12 x) (q_of_decimal lit))
          | None -> check ("FLT finite " ^ bits) false)
       | [ "F32"; bits; hex; lit ] ->
         incr oracle_records;
         let b = zs bits in
         (match fin_q b with
          | Some x ->
            check ("F32 ext_bits " ^ bits) (qeq x (q_of_hex hex));
            check ("F32 q12 " ^ bits) (qeq (api_q12 x) (q_of_decimal lit))
          | None -> check ("F32 finite " ^ bits) false)
       | [ "NONFIN"; bits; kind ] ->
         incr oracle_records;
         let e = api_ext_bits (zs bits) in
         check ("NONFIN " ^ bits)
           (match kind, e with "nan", XNaN | "inf", XPosInf | "-inf", XNegInf -> true | _ -> false)
       | [ "MOD"; a; m; tr; fl ] ->
         incr oracle_records;
         let a = zs a and m = zs m in
         (* C % is the truncated remainder; the floor remainder is in [0, m) *)
         check ("MOD trunc " ^ line) (api_eval_pred (PTruncModEq (m, zs tr)) (VZ a));
         check ("MOD floor " ^ line) (api_eval_pred (PFloorModEq (m, zs fl)) (VZ a));
         check ("MOD gamma " ^ line) (api_in_gamma (IItv (Z.sub a (z 100), Z.add a (z 100), zs fl, m)) (VZ a))
       | "GHOST" :: name :: which :: rest ->
         incr oracle_records;
         (match List.assoc_opt name ghost_progs with
          | None -> check ("GHOST unknown " ^ name) false
          | Some s ->
            let s' = if which = "erased" then api_ghost_erase s else s in
            (match api_ghost_exec [] 100 s' init6 with
             | Some m -> check ("GHOST " ^ name ^ " " ^ which) (ng_state m = rest)
             | None -> check ("GHOST " ^ name ^ " " ^ which ^ " terminates") false))
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic

let () =
  match Sys.getenv_opt "DIFF_ORACLE_FILE" with
  | Some f when Sys.file_exists f -> replay_oracle f
  | _ -> check "oracle file present" false

let () =
  (* the oracle-pinned agreement of the legal programs is the erasure claim *)
  List.iter
    (fun (n, s) ->
       let full = api_ghost_exec [] 100 s init6 and er = api_ghost_exec [] 100 (api_ghost_erase s) init6 in
       match full, er with
       | Some a, Some b ->
         let agree = api_ghost_agree_on gi6 (List.map z [ 1; 2; 3; 4; 5; 6 ]) a b in
         check ("ghost oracle verdict " ^ n) (agree = api_ghost_check gi6 [] s || not (api_ghost_check gi6 [] s))
       | _ -> check ("ghost oracle exec " ^ n) false)
    ghost_progs;
  check "ghost_eval add deref" (Z.equal (api_ghost_eval init6 (GAdd (GDeref (z 4), v 2))) (z 12))

(* ------------------------------------------------------------------------- *)
(* 3. Sweeps                                                                 *)
(* ------------------------------------------------------------------------- *)

let rint n = Random.int n
let pick l = List.nth l (rint (List.length l))

(* -- 3a. consolidation ----------------------------------------------------- *)

let valid_like = function CValid | CConsideredValid -> true | _ -> false
let is_false_s = function EFalseIfReach | EFalseAndReach -> true | _ -> false

let random_db ?(no_false = false) ?(acyclic = false) n =
  let kinds = [ KNormal; KNormal; KNormal; KCheck; KAdmitted; KUnverifiable ] in
  List.init n (fun i ->
      let id = i + 1 in
      let ne = rint 4 in
      let ems =
        List.init ne (fun e ->
            let st =
              if no_false then pick [ ETrue; ETrue; EDontKnow ]
              else pick [ ETrue; ETrue; EDontKnow; EFalseIfReach; EFalseAndReach ]
            in
            let hyps =
              List.filter (fun h -> (not acyclic || h > id) && rint 3 = 0) (List.init n (fun k -> k + 1))
            in
            em (e + 1) st hyps)
      in
      pe id (if acyclic then pick [ KNormal; KNormal; KCheck ] else pick kinds) ems)

let db_ems db p = match List.find_opt (fun x -> Z.equal x.pe_id p) db with Some x -> x.pe_ems | None -> []
let db_kind db p = match List.find_opt (fun x -> Z.equal x.pe_id p) db with Some x -> x.pe_kind | None -> KNormal

let sound_tv db tv =
  List.for_all
    (fun x ->
       let p = x.pe_id in
       List.for_all
         (fun e ->
            let hyps_true = List.for_all tv e.em_hyps in
            (not (e.em_status = ETrue && hyps_true) || tv p) && (not (is_false_s e.em_status && hyps_true) || not (tv p)))
         x.pe_ems
       && (x.pe_kind <> KAdmitted || tv p)
       && (not (x.pe_kind = KUnverifiable && x.pe_ems = []) || tv p))
    db

let tv_of n mask = fun p -> let i = Z.to_int p - 1 in i >= 0 && i < n && (mask lsr i) land 1 = 1

(* number of (db, tv, p) witnesses where [f] claims valid but tv p is false *)
let cons_unsound f dbs =
  List.fold_left
    (fun acc (n, db) ->
       let st = List.init n (fun i -> f db (z (i + 1))) in
       let bad = ref 0 in
       for mask = 0 to (1 lsl n) - 1 do
         let tv = tv_of n mask in
         if sound_tv db tv then
           List.iteri (fun i s -> if valid_like s && not (tv (z (i + 1))) then incr bad) st
       done;
       acc + !bad)
    0 dbs

let cons_dbs = List.init 400 (fun _ -> let n = 1 + rint 5 in (n, random_db n))
let order_of n = List.sort (fun _ _ -> rint 3 - 1) (List.init n (fun i -> z (i + 1)))
let cons_v_unsound = cons_unsound api_consolidate cons_dbs
let cons_up_unsound =
  cons_unsound (fun db p -> api_consolidate_upstream db (order_of (List.length db)) p) cons_dbs

(* false_reachable_reported: hypothesis-free False_and_reachable is reported *)
let far_unreported f dbs =
  List.fold_left
    (fun acc (_, db) ->
       acc
       + List.length
           (List.filter
              (fun x ->
                 x.pe_kind <> KAdmitted
                 && List.exists (fun e -> e.em_status = EFalseAndReach && e.em_hyps = []) x.pe_ems
                 && not (List.mem (f db x.pe_id) [ CInvalid; CInconsistent ]))
              db))
    0 dbs

let far_v = far_unreported api_consolidate cons_dbs
let far_up = far_unreported (fun db p -> api_consolidate_upstream db [] p) cons_dbs

(* refinement: on acyclic graphs without False emissions, every query
   order of the upstream model equals the verified model *)
let refine_cases = ref 0
let refine_diff = ref 0
let () =
  for _ = 1 to 300 do
    let n = 1 + rint 6 in
    let db = random_db ~no_false:true ~acyclic:true n in
    for _ = 1 to 3 do
      let ord = order_of n in
      List.iter
        (fun x ->
           incr refine_cases;
           if api_consolidate_upstream db ord x.pe_id <> api_consolidate db x.pe_id then incr refine_diff)
        db
    done
  done

(* local status / merge agree with consolidation on hypothesis-free leaves *)
let () =
  List.iter
    (fun (_, db) ->
       List.iter
         (fun x ->
            if List.for_all (fun e -> e.em_hyps = []) x.pe_ems && x.pe_kind <> KAdmitted
               && not (x.pe_kind = KUnverifiable && x.pe_ems = []) then begin
              let l = api_local_status x.pe_ems in
              let res = List.map (fun e -> (e, HValid)) (K.em_list l) in
              check "merge = consolidate on leaves" (api_merge res l = api_consolidate db x.pe_id);
              check "merge_upstream = consolidate_upstream on leaves"
                (api_merge_upstream res l = api_consolidate_upstream db [] x.pe_id)
            end)
         db)
    cons_dbs

(* -- 3b. proxy and classification ------------------------------------------ *)

let random_sites () =
  List.init (1 + rint 4) (fun _ -> { cs_direct = rint 2 = 0; cs_status = pick all_cstatus })

let proxy_unsound f =
  let bad = ref 0 in
  if f [] = CValid then incr bad;
  Random.init (seed + 11);
  for _ = 1 to 2000 do
    let s = random_sites () in
    if f s = CValid && not (List.for_all (fun c -> List.mem (api_reduce c.cs_status) [ HValid; HDead ]) s) then incr bad
  done;
  !bad

let proxy_v_unsound = proxy_unsound api_proxy
let proxy_up_unsound = proxy_unsound api_proxy_upstream

let invalid_like = function CInvalid | CInvalidUnderHyp | CInconsistent -> true | _ -> false
let all_rcat = [ RProved; RSkip; RPending; RReview; RInvalid ]
let pend_cases =
  []
  :: List.map (fun c -> [ c ]) all_rcat
  @ List.concat (List.map (fun a -> List.map (fun b -> [ a; b ]) all_rcat) all_rcat)
  @ [ [ RProved; RSkip; RPending ]; [ RSkip; RReview; RInvalid ]; [ RProved; RPending; RSkip ] ]

let classify_unsound f =
  let bad = ref 0 in
  List.iter
    (fun s ->
       List.iter
         (fun pend ->
            let r = f s pend in
            if invalid_like s && Z.lt (api_rsev r) (z 3) then incr bad)
         pend_cases)
    all_cstatus;
  !bad

let classify_v_unsound = classify_unsound api_classify
let classify_up_unsound = classify_unsound api_classify_upstream

let () =
  List.iter
    (fun s ->
       let t = api_dump s in
       check ("dump " ^ cstatus_name s)
         (match s, t with
          | CValid, TValid | CInvalid, TBug | CValidUnderHyp, TPartial | CInvalidUnderHyp, TAlarm
          | CInconsistent, TUnsound | CConsideredValid, TExtern | (CNeverTried | CUnknown), TDash
          | (CInvalidButDead | CValidButDead | CUnknownButDead), TDead -> true
          | _ -> false);
       check ("dump_valid_exact " ^ cstatus_name s) ((t = TValid) = (s = CValid));
       List.iter
         (fun pend ->
            let cv = api_classify s pend and cu = api_classify_upstream s pend in
            if s = CInvalidUnderHyp then check "classify invalid_under_hyp is RInvalid" (cv = RInvalid)
            else check "classify agrees with upstream outside InvalidUnderHyp" (cv = cu))
         pend_cases)
    all_cstatus;
  (* Exercise api_dump and api_classify across every consolidated status of the 400 random graphs,
     and verify that verified api_merge never fabricates TDead without an HInvalid hypothesis. *)
  let merge_dead_no_inv_v = ref 0 and merge_dead_no_inv_up = ref 0 in
  List.iter
    (fun (_, db) ->
       List.iter
         (fun x ->
            let sv = api_consolidate db x.pe_id in
            let su = api_consolidate_upstream db [] x.pe_id in
            check "graph dump_valid_exact v" ((api_dump sv = TValid) = (sv = CValid));
            check "graph dump_valid_exact up" ((api_dump su = TValid) = (su = CValid));
            let rv = api_classify sv [ RSkip ] in
            if invalid_like sv then check "graph classify_sound" (Z.geq (api_rsev rv) (z 3));
            let l = api_local_status x.pe_ems in
            let res =
              List.map
                (fun e ->
                   let h =
                     if e.em_hyps = [] then HValid
                     else pick [ HValid; HUnknown; HDead ]
                   in
                   (e, h))
                (K.em_list l)
            in
            if api_dump (api_merge res l) = TDead then incr merge_dead_no_inv_v;
            if api_dump (api_merge_upstream res l) = TDead then incr merge_dead_no_inv_up)
         db)
    cons_dbs;
  check "verified merge never fabricates TDead without HInvalid" (!merge_dead_no_inv_v = 0);
  check "upstream merge fabricates TDead without HInvalid somewhere" (!merge_dead_no_inv_up > 0)

(* -- 3c. ghost erasure ------------------------------------------------------ *)

(* Locations: 1, 2 non-ghost ints; 3 ghost int; 4 non-ghost pointer to 1|2;
   5 ghost pointer to 1|2; 6 ghost pointer to the ghost int 3; 7 non-ghost
   loop counter; 8 ghost loop counter. *)
let gl = List.map z [ 1; 2; 3; 4; 5; 6; 7; 8 ]
let gi8 =
  gi_of (fun l -> List.exists (Z.equal l) [ z 3; z 5; z 6; z 8 ])
    (fun l -> List.exists (Z.equal l) [ z 4; z 5; z 6 ])
    (fun l -> Z.equal l (z 6))

let rand_expr ghost_ok =
  let leaves =
    [ (fun () -> GConst (z (rint 5))); (fun () -> GVar (z (1 + rint 2))); (fun () -> GDeref (z 4)) ]
    @ (if ghost_ok then [ (fun () -> GVar (z 3)); (fun () -> GDeref (z 5)); (fun () -> GDeref (z 6)) ] else [])
  in
  let leaf () = (pick leaves) () in
  if rint 3 = 0 then GAdd (leaf (), leaf ()) else leaf ()

let any_expr () = rand_expr (rint 4 = 0)
let all_lvals = [ LVar (z 1); LVar (z 2); LVar (z 3); LDeref (z 4); LDeref (z 5); LDeref (z 6) ]

let rand_ginstr () =
  match rint 8 with
  | 0 | 1 | 2 -> ISet (pick all_lvals, any_expr ())
  | 3 -> IAddr (pick [ z 4; z 5; z 6 ], pick [ z 1; z 2; z 3 ])
  | 4 | 5 -> IBuiltin (pick all_lvals, any_expr ())
  | 6 -> IAsm (pick all_lvals, any_expr ())
  | _ -> ICall (z (1 + rint 2))

let countdown cnt k body =
  SSeq (SInstr (ISet (LVar cnt, GConst (z k))),
        SWhile (GVar cnt, SSeq (body, SInstr (ISet (LVar cnt, GAdd (GVar cnt, GConst (z (-1))))))))

let rec rand_ghost_stmt d =
  match rint (if d = 0 then 3 else 6) with
  | 0 | 1 | 2 -> SInstr (rand_ginstr ())
  | 3 -> SSeq (rand_ghost_stmt (d - 1), rand_ghost_stmt (d - 1))
  | 4 -> SIf (any_expr (), rand_ghost_stmt (d - 1), rand_ghost_stmt (d - 1))
  | _ -> if rint 2 = 0 then countdown (z 8) (rint 3) (rand_ghost_stmt (d - 1)) else SWhile (GConst Z.one, SSkip)

let rec rand_stmt d =
  match rint (if d = 0 then 3 else 7) with
  | 0 | 1 -> SInstr (rand_ginstr ())
  | 2 -> SGhost (rand_ghost_stmt 1)
  | 3 | 4 -> SSeq (rand_stmt (d - 1), rand_stmt (d - 1))
  | 5 -> SIf (any_expr (), rand_stmt (d - 1), rand_stmt (d - 1))
  | _ -> countdown (z 7) (rint 3) (rand_stmt (d - 1))

let rand_fenv () =
  [ (z 1, rand_ghost_stmt 2); (z 2, if rint 2 = 0 then SWhile (GConst Z.one, SSkip) else rand_ghost_stmt 1) ]

let rand_wt_mem () =
  let tbl = [ (z 1, z (rint 9)); (z 2, z (rint 9)); (z 3, z (rint 9)); (z 4, pick [ z 1; z 2 ]);
              (z 5, pick [ z 1; z 2 ]); (z 6, z 3); (z 7, z (rint 3)); (z 8, z (rint 3)) ] in
  tbl

(* m2 agrees with m1 on non-ghost locations, ghost ones re-drawn *)
let agreeing m1 =
  List.map (fun (l, v) -> if gi8.gi_ghost l then (l, (List.assoc l (rand_wt_mem ()))) else (l, v)) m1

let ghost_erasure_violations chkf progs =
  let bad = ref 0 in
  List.iter
    (fun (fe, s) ->
       if chkf fe s then
         for _ = 1 to 4 do
           let t1 = rand_wt_mem () in
           let t2 = agreeing t1 in
           let m1 = mem_of t1 and m2 = mem_of t2 in
           let full = api_ghost_exec fe 400 s m1 and er = api_ghost_exec fe 800 (api_ghost_erase s) m2 in
           let full2 = api_ghost_exec fe 800 s m1 and er2 = api_ghost_exec fe 400 (api_ghost_erase s) m2 in
           let fwd = match full, er with Some a, Some b -> api_ghost_agree_on gi8 gl a b | Some _, None -> false | None, _ -> true in
           let bwd = match er2, full2 with Some b, Some a -> api_ghost_agree_on gi8 gl a b | Some _, None -> false | None, _ -> true in
           if not (fwd && bwd) then incr bad
         done)
    progs;
  !bad

let ghost_progs_rand =
  Random.init (seed + 13);
  List.init 3000 (fun _ -> (rand_fenv (), rand_stmt 3))

let ghost_v_accepted = List.length (List.filter (fun (fe, s) -> api_ghost_check gi8 fe s) ghost_progs_rand)
let ghost_up_accepted = List.length (List.filter (fun (fe, s) -> api_ghost_check_upstream gi8 fe s) ghost_progs_rand)
let ghost_v_viol = ghost_erasure_violations (fun fe s -> api_ghost_check gi8 fe s) ghost_progs_rand
let ghost_up_viol = ghost_erasure_violations (fun fe s -> api_ghost_check_upstream gi8 fe s) ghost_progs_rand
let () =
  check "ghost verified accepts some programs" (ghost_v_accepted > 50);
  List.iter (fun (fe, s) ->
      if api_ghost_check gi8 fe s then check "verified accepted => upstream accepted" (api_ghost_check_upstream gi8 fe s))
    ghost_progs_rand;
  (* Thorough sweep of api_ghost_eval: exact semantics + non-interference on agreeing memories *)
  let rec ref_eval m = function
    | GConst k -> k
    | GVar x -> m x
    | GDeref p -> m (m p)
    | GAdd (a, b) -> Z.add (ref_eval m a) (ref_eval m b)
  in
  let eval_ok = ref true in
  let eval_ni_ok = ref true in
  Random.init (seed + 15);
  for _ = 1 to 500 do
    let t1 = rand_wt_mem () in
    let t2 = agreeing t1 in
    let m1 = mem_of t1 and m2 = mem_of t2 in
    let e_ng = rand_expr false in
    let e_any = GAdd (rand_expr true, rand_expr false) in
    let v1 = api_ghost_eval m1 e_ng and v2 = api_ghost_eval m2 e_ng in
    if not (Z.equal v1 (ref_eval m1 e_ng)) then eval_ok := false;
    if not (Z.equal v1 v2) then eval_ni_ok := false;
    let va = api_ghost_eval m1 e_any in
    if not (Z.equal va (ref_eval m1 e_any)) then eval_ok := false
  done;
  check "ghost_eval matches reference semantics (1000 evals)" !eval_ok;
  check "ghost_eval non-interference on non-ghost expressions (500 pairs)" !eval_ni_ok

(* -- 3d. generated assigns and asm frames --------------------------------- *)

let rec rand_cty d =
  match rint (if d = 0 then 3 else 6) with
  | 0 -> CInt
  | 1 -> CChar
  | 2 -> CStruct (rint 2 = 0)
  | 3 -> CPtr (rint 3 = 0, if rint 3 = 0 then CVoid else rand_cty (d - 1))
  | _ -> CPtr (rint 4 = 0, rand_cty (d - 1))

let rec wr t d = match t, d with
  | CPtr (false, _), 1 -> true
  | CPtr (_, u), k when k > 1 -> wr u (k - 1)
  | _ -> false
let rec sp t d = match t, d with
  | CStruct true, 0 -> true
  | CPtr (_, u), k when k > 0 -> sp u (k - 1)
  | _ -> false

let may_write pr =
  AGlobals :: (if pr.pr_variadic then [ AVarargs ] else [])
  @ List.concat
      (List.mapi
         (fun i t ->
            List.filter_map (fun d -> if wr t d then Some (ADeref (i, d)) else None) [ 1; 2; 3; 4 ]
            @ List.filter_map (fun d -> if sp t d then Some (AField (i, d)) else None) [ 0; 1; 2; 3; 4 ])
         pr.pr_params)

let rand_proto () = { pr_params = List.init (rint 4) (fun _ -> rand_cty 3); pr_variadic = rint 4 = 0 }
let protos =
  Random.init (seed + 17);
  List.init 1500 (fun _ -> rand_proto ())

let frame_misses gen =
  List.fold_left (fun acc pr -> acc + List.length (List.filter (fun l -> not (api_covers (gen pr) l)) (may_write pr))) 0 protos

let infer_v_miss = frame_misses api_infer_assigns
let infer_up_miss = frame_misses api_infer_assigns_upstream
let populate_v_miss =
  List.fold_left (fun acc m -> acc + frame_misses (fun pr -> api_populate_assigns m false pr)) 0 [ GMAcsl; GMFramac; GMSafe ]
let populate_up_miss =
  List.fold_left (fun acc m -> acc + frame_misses (fun pr -> api_populate_assigns_upstream m false pr)) 0 [ GMAcsl; GMFramac; GMSafe ]
let () =
  List.iter (fun m ->
      List.iter (fun hb ->
          let a = api_populate_allocates m hb and u = api_populate_allocates_upstream m hb in
          check "allocates verified: no claim without a body" (hb || a = None);
          check "allocates verified = upstream with a body" ((not hb) || a = u))
        [ true; false ])
    [ GMAcsl; GMFramac; GMSafe ]

let asm_stmts =
  Random.init (seed + 19);
  List.init 1500 (fun _ ->
      { asm_outs = List.filter (fun _ -> rint 2 = 0) [ 0; 1; 2; 3 ];
        asm_ins = List.init (rint 3) (fun _ -> match rint 3 with 0 -> AInPtr (rint 4) | 1 -> AInAddrOf (rint 4) | _ -> AInScalar);
        asm_memory = rint 3 = 0 })

let asm_universe = List.init 4 (fun x -> ALObj x) @ List.init 4 (fun k -> ALThrough k)
let asm_may_write a l =
  a.asm_memory
  || (match l with ALObj x -> List.mem x a.asm_outs | ALThrough k -> List.mem (AInPtr k) a.asm_ins | ALAll -> false)
let asm_misses gen =
  List.fold_left
    (fun acc a -> acc + List.length (List.filter (fun l -> asm_may_write a l && not (api_asm_covers (gen a) l)) asm_universe))
    0 asm_stmts
let asm_v_miss = asm_misses api_asm_assigns
let asm_up_miss = asm_misses api_asm_assigns_upstream

(* -- 3e. value2acsl -------------------------------------------------------- *)

let pow2 k = Z.shift_left Z.one k
let rand_bits () =
  match rint 10 with
  | 0 -> Z.of_int (1 + rint 1000) (* subnormal *)
  | 1 -> pick [ bits_one; bits_third; bits_quarter; bits_1e308; bits_of_float 0.1; bits_of_float (-0.1) ]
  | 2 -> bits_of_float (Int32.float_of_bits (Random.int32 Int32.max_int))
  | 3 -> bits_of_float (float_of_int (rint 2000 - 1000))
  | _ ->
    let e = 1023 + rint 120 - 60 in
    let m = Z.of_int64 (Random.int64 (Int64.shift_left 1L 52)) in
    Z.add (Z.add (Z.shift_left (z e) 52) m) (if rint 2 = 0 then pow2 63 else Z.zero)

let fl_le a b = match api_ext_bits a, api_ext_bits b with
  | XFin x, XFin y -> K.qle_bool x y | _ -> false

let rand_ival_member () =
  match rint 5 with
  | 0 ->
    let l = List.init (1 + rint 4) (fun _ -> z (rint 41 - 20)) in
    (ISmall l, VZ (pick l))
  | 1 ->
    let m = z (1 + rint 8) in
    let r = Z.of_int (rint (Z.to_int m)) in
    let lo = z (rint 200 - 150) in
    let hi = Z.add lo (z (rint 200)) in
    let x = Z.add lo (z (rint (1 + Z.to_int (Z.sub hi lo)))) in
    (IItv (lo, hi, r, m), VZ x)
  | 2 ->
    let m = z (1 + rint 8) in
    let r = Z.of_int (rint (Z.to_int m)) in
    let lo = if rint 2 = 0 then Some (z (rint 200 - 150)) else None in
    let hi = if rint 2 = 0 then Some (z (rint 200 - 50)) else None in
    let x = z (rint 400 - 200) in
    (IItvOpt (lo, hi, r, m), VZ x)
  | 3 ->
    (IFloatEmpty true, VF bits_nan)
  | _ ->
    let a = rand_bits () and b = rand_bits () in
    let lo, hi = if fl_le a b then a, b else b, a in
    let nan = rint 3 = 0 in
    let v = if nan && rint 2 = 0 then bits_nan else pick [ lo; hi; rand_bits () ] in
    (IFloat (lo, hi, nan), VF v)

let gamma_cases =
  Random.init (seed + 23);
  List.filter_map (fun _ -> let a, x = rand_ival_member () in if api_in_gamma a x then Some (a, x) else None)
    (List.init 20000 (fun _ -> ()))

let v2a_unsound f = List.length (List.filter (fun (a, x) -> not (api_eval_pred (f a) x)) gamma_cases)
let v2a_v_unsound = v2a_unsound api_value2acsl
let v2a_up_unsound = v2a_unsound api_value2acsl_upstream

let () =
  check "consolidation verified sound" (cons_v_unsound = 0);
  check "consolidation upstream unsound somewhere" (cons_up_unsound > 0);
  check "false_and_reachable reported (verified)" (far_v = 0);
  check "false_and_reachable dropped somewhere (upstream)" (far_up > 0);
  check "upstream refines to verified on acyclic no-False graphs" (!refine_diff = 0);
  check "proxy verified sound" (proxy_v_unsound = 0);
  check "proxy upstream unsound somewhere" (proxy_up_unsound > 0);
  check "classify verified sound" (classify_v_unsound = 0);
  check "classify upstream unsound somewhere" (classify_up_unsound > 0);
  check "ghost verified erasure sound" (ghost_v_viol = 0);
  check "ghost upstream erasure violated somewhere" (ghost_up_viol > 0);
  check "infer verified frame sound" (infer_v_miss = 0 && populate_v_miss = 0);
  check "infer upstream frame misses" (infer_up_miss > 0 && populate_up_miss > 0);
  check "asm verified frame sound" (asm_v_miss = 0);
  check "asm upstream frame misses" (asm_up_miss > 0);
  check "value2acsl verified sound" (v2a_v_unsound = 0);
  check "value2acsl upstream unsound somewhere" (v2a_up_unsound > 0);
  check "gamma sweep size" (List.length gamma_cases > 5000)

(* ------------------------------------------------------------------------- *)
(* 4. Mutants                                                                *)
(* ------------------------------------------------------------------------- *)

(* M1: verified consolidation that assumes a property met on a cycle valid *)
let rec cons_mut db fuel path p =
  if fuel = 0 then CUnknown
  else if List.exists (Z.equal p) path then CConsideredValid
  else
    let l = api_local_status (db_ems db p) in
    match db_kind db p, l with
    | KAdmitted, _ -> CConsideredValid
    | KUnverifiable, LNeverTried -> CConsideredValid
    | _, LNeverTried -> CNeverTried
    | _ ->
      let res =
        List.map (fun e ->
            (e, K.hyp_fold_v (List.map (fun h -> api_reduce (cons_mut db (fuel - 1) (p :: path) h)) e.em_hyps)))
          (K.em_list l)
      in
      api_merge res l

(* M4: ghost checker accepting builtin writes in ghost code *)
let rec chk_mut gi fe = function
  | SSkip -> true
  | SInstr i -> K.instr_ok_ng gi i
  | SGhost a -> chk_g_mut gi fe a
  | SSeq (a, b) -> chk_mut gi fe a && chk_mut gi fe b
  | SIf (e, a, b) -> (not (K.reads_ghost gi e)) && chk_mut gi fe a && chk_mut gi fe b
  | SWhile (e, b) | SWhileVar (_, e, b) -> (not (K.reads_ghost gi e)) && chk_mut gi fe b
and chk_g_mut gi fe = function
  | SSkip -> true
  | SInstr (IBuiltin _) -> true
  | SInstr (ISet (lv, _)) -> K.lv_ok_g gi lv
  | SInstr (IAddr (p, x)) -> K.addr_ok gi p x && gi.gi_ghost p
  | SInstr (IAsm (lv, _)) -> K.lv_ok_g gi lv
  | SInstr (ICall g) -> (match K.gf_find fe g with Some b -> K.ghost_leaf gi b | None -> false)
  | SGhost a -> chk_g_mut gi fe a
  | SSeq (a, b) | SIf (_, a, b) -> chk_g_mut gi fe a && chk_g_mut gi fe b
  | SWhile _ | SWhileVar _ -> false

let v2a_mut f = function IFloat _ as a -> f a | a -> api_value2acsl a
let mutants = [
  ("cycle_assumed_valid", cons_unsound (fun db p -> cons_mut db (List.length db + 1) [] p) cons_dbs > 0);
  ("drop_nan_disjunct",
   v2a_unsound (v2a_mut (function IFloat (lo, hi, _) -> api_value2acsl (IFloat (lo, hi, false)) | a -> api_value2acsl a)) > 0);
  ("truncated_mod",
   v2a_unsound (function
       | IItv (lo, hi, r, m) when Z.gt m Z.one -> PAnd (PGeZ lo, PAnd (PLeZ hi, PTruncModEq (m, r)))
       | a -> api_value2acsl a) > 0);
  ("accept_builtin_writes", ghost_erasure_violations (fun fe s -> chk_mut gi8 fe s) ghost_progs_rand > 0);
  ("inward_12_digit_bounds",
   v2a_unsound (v2a_mut (function
       | IFloat (lo, hi, nan) ->
         let r = PAnd (K.lo_pred api_q12 lo, K.hi_pred api_q12 hi) in
         if nan then POr (PIsNaN, r) else r
       | a -> api_value2acsl a)) > 0);
  ("proxy_direct_sites_only", proxy_unsound (K.proxy false) > 0);
  ("proxy_empty_valid", proxy_unsound (fun s -> if s = [] then CValid else api_proxy s) > 0);
  ("sym_conflict_valid_but_dead",
   let e1 = em 1 ETrue [] and e2 = em 2 EFalseAndReach [ 2 ] in
   api_dump (api_merge_upstream [ (e1, HValid); (e2, HUnknown) ] (LInconsistent ([ e1 ], [ e2 ]))) = TDead);
  ("classify_invalid_under_hyp_pending", classify_unsound K.classify_up > 0);
  ("asm_ignore_memory_clobber", asm_misses (fun a -> api_asm_assigns { a with asm_memory = false }) > 0);
]
let () = List.iter (fun (n, c) -> check ("mutant caught " ^ n) c) mutants

(* ------------------------------------------------------------------------- *)
(* 5. Model side of Parts B, C, D                                            *)
(* ------------------------------------------------------------------------- *)

let jstr = function `String s -> s | `Int i -> string_of_int i | _ -> failwith "string expected"
let jint = function `Int i -> i | `String s -> int_of_string s | _ -> failwith "int expected"
let jbool = function `Bool b -> b | _ -> failwith "bool expected"
let jlist = function `List l -> l | `Null -> [] | _ -> failwith "list expected"
let mem k = function `Assoc l -> (try List.assoc k l with Not_found -> `Null) | _ -> `Null

let emitted_of = function
  | "T" -> ETrue | "DK" -> EDontKnow | "FIR" -> EFalseIfReach | "FAR" -> EFalseAndReach
  | s -> failwith ("status " ^ s)
let kind_of = function
  | "admit" -> KAdmitted | "check" -> KCheck | "unverif" -> KUnverifiable | _ -> KNormal

let db_of_json nodes =
  List.map
    (fun n ->
       pe (jint (mem "id" n)) (kind_of (jstr (mem "kind" n)))
         (List.map
            (fun e -> em (jint (mem "e" e)) (emitted_of (jstr (mem "s" e))) (List.map jint (jlist (mem "h" e))))
            (jlist (mem "ems" n))))
    nodes

let rec cty_of = function
  | `String "int" -> CInt
  | `String "char" -> CChar
  | `String "void" -> CVoid
  | `List [ `String "ptr"; c; u ] -> CPtr (jbool c, cty_of u)
  | `List [ `String "struct"; p ] -> CStruct (jbool p)
  | _ -> failwith "cty"

let rec gexpr_of = function
  | `List [ `String "c"; n ] -> GConst (z (jint n))
  | `List [ `String "v"; x ] -> GVar (z (jint x))
  | `List [ `String "d"; p ] -> GDeref (z (jint p))
  | `List [ `String "add"; a; b ] -> GAdd (gexpr_of a, gexpr_of b)
  | _ -> failwith "gexpr"
let glval_of = function
  | `List [ `String "var"; x ] -> LVar (z (jint x))
  | `List [ `String "deref"; p ] -> LDeref (z (jint p))
  | _ -> failwith "glval"
let rec gstmt_of = function
  | `List [ `String "skip" ] -> SSkip
  | `List [ `String "set"; lv; e ] -> SInstr (ISet (glval_of lv, gexpr_of e))
  | `List [ `String "addr"; p; x ] -> SInstr (IAddr (z (jint p), z (jint x)))
  | `List [ `String "builtin"; lv; e ] -> SInstr (IBuiltin (glval_of lv, gexpr_of e))
  | `List [ `String "asm"; lv; e ] -> SInstr (IAsm (glval_of lv, gexpr_of e))
  | `List [ `String "call"; g ] -> SInstr (ICall (z (jint g)))
  | `List [ `String "ghost"; s ] -> SGhost (gstmt_of s)
  | `List [ `String "seq"; a; b ] -> SSeq (gstmt_of a, gstmt_of b)
  | `List [ `String "if"; e; a; b ] -> SIf (gexpr_of e, gstmt_of a, gstmt_of b)
  | `List [ `String "while"; e; s ] -> SWhile (gexpr_of e, gstmt_of s)
  | _ -> failwith "gstmt"

let ival_of j =
  match jlist j with
  | [ `String "float"; lo; hi; nan ] -> IFloat (zs (jstr lo), zs (jstr hi), jbool nan)
  | [ `String "itv"; lo; hi; r; m ] -> IItv (zs (jstr lo), zs (jstr hi), zs (jstr r), zs (jstr m))
  | [ `String "small"; l ] -> ISmall (List.map (fun x -> zs (jstr x)) (jlist l))
  | _ -> failwith "ival"

let mode_of = function "acsl" -> GMAcsl | "safe" -> GMSafe | _ -> GMFramac

let model_eval inp =
  let cons =
    List.map
      (fun c ->
         let db = db_of_json (jlist (mem "nodes" c)) in
         let qs = List.map (fun x -> z (jint x)) (jlist (mem "queries" c)) in
         (* step i: the live Consolidation.get of q_i after q_1 .. q_{i-1} *)
         let rec steps pre = function
           | [] -> []
           | q :: r -> (q, api_consolidate_upstream db (List.rev pre) q, api_consolidate db q) :: steps (q :: pre) r
         in
         `Assoc [ ("case", mem "case" c);
                  ("steps", `List (List.map (fun (q, u, v) ->
                       `Assoc [ ("q", `Int (Z.to_int q)); ("up", `String (cstatus_name u)); ("v", `String (cstatus_name v)) ])
                       (steps [] qs))) ])
      (jlist (mem "consolidation" inp))
  in
  let v2a =
    List.map
      (fun c ->
         let a = ival_of (mem "ival" c) in
         `Assoc [ ("case", mem "case" c); ("up", pred_json (api_value2acsl_upstream a)); ("v", pred_json (api_value2acsl a)) ])
      (jlist (mem "value2acsl" inp))
  in
  let q12 =
    List.map
      (fun b ->
         let bits = zs (jstr b) in
         match api_ext_bits bits with
         | XFin x -> `Assoc [ ("bits", b); ("q", `String (q_str x)); ("q12", `String (q_str (api_q12 x))) ]
         | XNaN -> `Assoc [ ("bits", b); ("q", `String "nan") ]
         | XPosInf -> `Assoc [ ("bits", b); ("q", `String "inf") ]
         | XNegInf -> `Assoc [ ("bits", b); ("q", `String "-inf") ])
      (jlist (mem "q12" inp))
  in
  let infer =
    List.map
      (fun c ->
         let pr = { pr_params = List.map cty_of (jlist (mem "params" c)); pr_variadic = jbool (mem "variadic" c) } in
         let m = mode_of (jstr (mem "mode" c)) and hb = jbool (mem "has_body" c) in
         let alloc = function None -> `String "ANY" | Some l -> `List (List.map (fun a -> `String (aloc_str a)) l) in
         `Assoc [ ("case", mem "case" c);
                  ("up", clause_json (api_populate_assigns_upstream m hb pr));
                  ("v", clause_json (api_populate_assigns m hb pr));
                  ("alloc_up", alloc (api_populate_allocates_upstream m hb));
                  ("alloc_v", alloc (api_populate_allocates m hb));
                  ("missed_up", `List (List.map (fun l -> `String (aloc_str l))
                                         (List.filter (fun l -> not (api_covers (api_populate_assigns_upstream m hb pr) l)) (may_write pr))));
                  ("missed_v", `List (List.map (fun l -> `String (aloc_str l))
                                        (List.filter (fun l -> not (api_covers (api_populate_assigns m hb pr) l)) (may_write pr)))) ])
      (jlist (mem "infer" inp))
  in
  let asm =
    List.map
      (fun c ->
         let ins =
           List.map (fun i -> match jlist i with
               | [ `String "ptr"; k ] -> AInPtr (jint k)
               | [ `String "addr"; x ] -> AInAddrOf (jint x)
               | _ -> AInScalar) (jlist (mem "ins" c)) in
         let a = { asm_outs = List.map jint (jlist (mem "outs" c)); asm_ins = ins; asm_memory = jbool (mem "memory" c) } in
         let ls l = `List (List.map (fun x -> `String (asmloc_str x)) l) in
         `Assoc [ ("case", mem "case" c); ("up", ls (api_asm_assigns_upstream a)); ("v", ls (api_asm_assigns a)) ])
      (jlist (mem "asm" inp))
  in
  let ghost =
    List.map
      (fun c ->
         let info = mem "info" c in
         let set k = List.map (fun x -> z (jint x)) (jlist (mem k info)) in
         let gs = set "ghost" and ps = set "ptr" and pgs = set "pghost" in
         let inl l x = List.exists (Z.equal x) l in
         let gi = gi_of (inl gs) (inl ps) (inl pgs) in
         let fe = List.map (fun f -> (z (jint (mem "id" f)), gstmt_of (mem "body" f))) (jlist (mem "fenv" c)) in
         let s = gstmt_of (mem "prog" c) in
         let m = mem_of (List.map (fun p -> match jlist p with [ a; b ] -> (z (jint a), z (jint b)) | _ -> failwith "mem") (jlist (mem "mem" c))) in
         let locs = List.map (fun x -> z (jint x)) (jlist (mem "locs" c)) in
         let fuel = 2000 in
         let run s = match api_ghost_exec fe fuel s m with
           | Some m' -> `List (List.map (fun l -> `Int (Z.to_int (m' l))) locs)
           | None -> `String "nonterm" in
         `Assoc [ ("case", mem "case" c);
                  ("up", `Bool (api_ghost_check_upstream gi fe s)); ("v", `Bool (api_ghost_check gi fe s));
                  ("full", run s); ("erased", run (api_ghost_erase s)) ])
      (jlist (mem "ghost" inp))
  in
  `Assoc [ ("consolidation", `List cons); ("value2acsl", `List v2a); ("q12", `List q12);
           ("infer", `List infer); ("asm", `List asm); ("ghost", `List ghost) ]

let model_cases = ref 0
let () =
  match Sys.getenv_opt "DIFF_MODEL_IN" with
  | Some f when Sys.file_exists f ->
    let out = model_eval (J.from_file f) in
    (match out with
     | `Assoc l -> List.iter (fun (_, v) -> model_cases := !model_cases + List.length (jlist v)) l
     | _ -> ());
    let o = try Sys.getenv "DIFF_MODEL_OUT" with Not_found -> "model_out.json" in
    J.to_file o out
  | _ -> ()

(* ------------------------------------------------------------------------- *)
(* Report                                                                    *)
(* ------------------------------------------------------------------------- *)

let cyclic_diamond_elapsed_ms = ref 0.0
let cyclic_diamond_status = ref ""
let acyclic_diamond_status = ref ""

let () =
  let n_diam = 50 in
  let db_cyclic_diamond =
    List.init n_diam (fun i ->
        let id = i + 1 in
        let hyps =
          if id < n_diam then [ id + 1; min n_diam (id + 2) ]
          else [ 1; n_diam + 1 ]
        in
        pe id KNormal [ em 10 ETrue hyps ])
    @ [ pe (n_diam + 1) KNormal [] ]
  in
  let db_acyclic_diamond =
    List.init n_diam (fun i ->
        let id = i + 1 in
        let hyps =
          if id < n_diam then [ id + 1; min n_diam (id + 2) ]
          else []
        in
        pe id KNormal [ em 10 ETrue hyps ])
  in
  let t0 = Sys.time () in
  let s_cyc = api_consolidate db_cyclic_diamond (z 1) in
  let s_cyc_tail = api_consolidate db_cyclic_diamond (z n_diam) in
  let s_acyc = api_consolidate db_acyclic_diamond (z 1) in
  let dt_ms = (Sys.time () -. t0) *. 1000.0 in
  cyclic_diamond_elapsed_ms := dt_ms;
  cyclic_diamond_status := cstatus_name s_cyc;
  acyclic_diamond_status := cstatus_name s_acyc;
  check "scale 50-node cyclic diamond root" (s_cyc = CValidUnderHyp);
  check "scale 50-node cyclic diamond tail" (s_cyc_tail = CValidUnderHyp);
  check "scale 50-node acyclic diamond root" (s_acyc = CValid);
  check "scale 50-node cyclic diamond < 50ms" (dt_ms < 50.0);
  Printf.printf "[diff-E] 50-node cyclic diamond: %.3f ms (cyclic=%s, acyclic=%s)\n"
    dt_ms !cyclic_diamond_status !acyclic_diamond_status

let () =
  let exercised = List.filter (fun n -> Hashtbl.mem calls n) ops_declared in
  List.iter (fun n -> if not (Hashtbl.mem calls n) then check ("op exercised " ^ n) false) ops_declared;
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let i n = `Int n in
  let j =
    `Assoc [
      ("ops_declared", i (List.length ops_declared));
      ("ops_exercised", i (List.length exercised));
      ("op_calls", `Assoc (List.map (fun n -> (n, i (try Hashtbl.find calls n with Not_found -> 0))) ops_declared));
      ("checks", i !checks);
      ("failures", `List (List.map (fun s -> `String s) (List.rev !failures)));
      ("oracle_records_checked", i !oracle_records);
      ("model_cases_evaluated", i !model_cases);
      ("scale_regression", `Assoc [
          ("nodes", i 50);
          ("elapsed_ms", `Float !cyclic_diamond_elapsed_ms);
          ("threshold_ms", `Float 50.0);
          ("cyclic_status", `String !cyclic_diamond_status);
          ("acyclic_status", `String !acyclic_diamond_status);
          ("passed", `Bool (!cyclic_diamond_status = "CValidUnderHyp"
                            && !acyclic_diamond_status = "CValid"
                            && !cyclic_diamond_elapsed_ms < 50.0)) ]);
      ("sweeps", `Assoc [
          ("consolidation_graphs", i (List.length cons_dbs));
          ("consolidation_verified_unsound", i cons_v_unsound);
          ("consolidation_upstream_unsound", i cons_up_unsound);
          ("false_and_reachable_unreported_verified", i far_v);
          ("false_and_reachable_unreported_upstream", i far_up);
          ("refinement_cases", i !refine_cases);
          ("refinement_differences", i !refine_diff);
          ("proxy_verified_unsound", i proxy_v_unsound);
          ("proxy_upstream_unsound", i proxy_up_unsound);
          ("classify_verified_unsound", i classify_v_unsound);
          ("classify_upstream_unsound", i classify_up_unsound);
          ("ghost_programs", i (List.length ghost_progs_rand));
          ("ghost_verified_accepted", i ghost_v_accepted);
          ("ghost_upstream_accepted", i ghost_up_accepted);
          ("ghost_verified_erasure_violations", i ghost_v_viol);
          ("ghost_upstream_erasure_violations", i ghost_up_viol);
          ("prototypes", i (List.length protos));
          ("infer_verified_missed", i (infer_v_miss + populate_v_miss));
          ("infer_upstream_missed", i (infer_up_miss + populate_up_miss));
          ("asm_statements", i (List.length asm_stmts));
          ("asm_verified_missed", i asm_v_miss);
          ("asm_upstream_missed", i asm_up_miss);
          ("gamma_members", i (List.length gamma_cases));
          ("value2acsl_verified_unsound", i v2a_v_unsound);
          ("value2acsl_upstream_unsound", i v2a_up_unsound) ]);
      ("mutants", `List (List.map (fun (n, c) -> `Assoc [ ("name", `String n); ("caught", `Bool c) ]) mutants)) ]
  in
  J.to_file out j;
  Printf.printf "[diff-E] %d checks, %d failures, %d/%d ops exercised, %d oracle records, %d model cases, mutants caught %d/%d\n"
    !checks (List.length !failures) (List.length exercised) (List.length ops_declared) !oracle_records !model_cases
    (List.length (List.filter snd mutants)) (List.length mutants);
  List.iter (fun f -> Printf.printf "[diff-E] FAILURE %s\n" f) (List.rev !failures)
