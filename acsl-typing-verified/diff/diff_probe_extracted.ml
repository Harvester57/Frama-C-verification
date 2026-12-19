(* Part E: native harness over the extracted Acsl_typing_core_rocq.
   1. Oracle replay: every line of the Part A C99 oracle against the model
      (DIV: api_teval / api_fold / api_fsem; CAST_BOOL and WRAP: api_wrap,
      api_in_range, api_elab_cast + api_run_cast, api_numeric_coerce +
      api_denote; XOR: api_pxor + api_peval; DNE / FDEQ / DBITS / FBITS:
      api_c_literal, api_suffixed_literal, api_numeric_coerce, api_denote,
      api_qeq).
   2. Live-defect witnesses: every [_upstream] operation is refuted at the
      concrete point of its NegativeWitnesses theorem; the verified one
      is not.
   3. Seeded property sweeps checking the proved theorems at run time
      (fold vs fsem, smart constructors vs peval, numeric_coerce
      preserves denote, merge completeness, check_def => monotone step,
      ptr sub compatibility, unify soundness, implicit_int range
      inclusion, wrap / casts / scoping / substitution / labels). The
      [_upstream] operations are swept on the same families and their
      refutations are counted.
   4. Mutants: deliberately broken variants, each must be caught.
   5. Model side of Part D (the live-probe case file).
   Every api_* value is called through a recording shadow; the set of
   operations called is reported (coverage against the .mli is checked
   by diff_driver.py). Writes JSON to $DIFF_EXTRACTED_OUT. *)

module BigZ = Z
module M = Acsl_typing_core_rocq
open Acsl_typing_core_rocq

(* ------------------------------------------------------------------ *)
(* Recording shadows of the 47 exported operations                     *)
(* ------------------------------------------------------------------ *)

let used : (string, unit) Hashtbl.t = Hashtbl.create 64
let mk n = Hashtbl.replace used n ()
let api_ik_min k = mk "api_ik_min"; M.api_ik_min k
let api_ik_max k = mk "api_ik_max"; M.api_ik_max k
let api_wrap k v = mk "api_wrap"; M.api_wrap k v
let api_in_range k v = mk "api_in_range"; M.api_in_range k v
let api_unify a b = mk "api_unify"; M.api_unify a b
let api_is_instance a b = mk "api_is_instance"; M.api_is_instance a b
let api_apply_subst s t = mk "api_apply_subst"; M.api_apply_subst s t
let api_env_of_list l = mk "api_env_of_list"; M.api_env_of_list l
let api_teval e t = mk "api_teval"; M.api_teval e t
let api_peval e p = mk "api_peval"; M.api_peval e p
let api_pand p q = mk "api_pand"; M.api_pand p q
let api_por p q = mk "api_por"; M.api_por p q
let api_pnot p = mk "api_pnot"; M.api_pnot p
let api_pxor p q = mk "api_pxor"; M.api_pxor p q
let api_pxor_upstream p q = mk "api_pxor_upstream"; M.api_pxor_upstream p q
let api_pimplies p q = mk "api_pimplies"; M.api_pimplies p q
let api_pif c p q = mk "api_pif"; M.api_pif c p q
let api_piff p q = mk "api_piff"; M.api_piff p q
let api_pforall vs p = mk "api_pforall"; M.api_pforall vs p
let api_pexists vs p = mk "api_pexists"; M.api_pexists vs p
let api_fold t = mk "api_fold"; M.api_fold t
let api_fold_upstream t = mk "api_fold_upstream"; M.api_fold_upstream t
let api_fsem e t = mk "api_fsem"; M.api_fsem e t
let api_c_literal fk m e = mk "api_c_literal"; M.api_c_literal fk m e
let api_suffixed_literal fk m e = mk "api_suffixed_literal"; M.api_suffixed_literal fk m e
let api_denote t = mk "api_denote"; M.api_denote t
let api_numeric_coerce lt t = mk "api_numeric_coerce"; M.api_numeric_coerce lt t
let api_numeric_coerce_upstream lt t = mk "api_numeric_coerce_upstream"; M.api_numeric_coerce_upstream lt t
let api_qeq a b = mk "api_qeq"; M.api_qeq a b
let api_is_exact_float r = mk "api_is_exact_float"; M.api_is_exact_float r
let api_is_exact_float_upstream r = mk "api_is_exact_float_upstream"; M.api_is_exact_float_upstream r
let api_fits_in_int_width ib s b v = mk "api_fits_in_int_width"; M.api_fits_in_int_width ib s b v
let api_fits_in_int_width_upstream ib s b v = mk "api_fits_in_int_width_upstream"; M.api_fits_in_int_width_upstream ib s b v
let api_truncate_int_width ib s b v = mk "api_truncate_int_width"; M.api_truncate_int_width ib s b v
let api_truncate_int_width_upstream ib s b v = mk "api_truncate_int_width_upstream"; M.api_truncate_int_width_upstream ib s b v
let api_type_acsl_wchar s b cs = mk "api_type_acsl_wchar"; M.api_type_acsl_wchar s b cs
let api_type_acsl_wchar_upstream cs = mk "api_type_acsl_wchar_upstream"; M.api_type_acsl_wchar_upstream cs
let api_check_acsl_narrow_char_codes cs = mk "api_check_acsl_narrow_char_codes"; M.api_check_acsl_narrow_char_codes cs
let api_check_acsl_narrow_char_codes_upstream cs = mk "api_check_acsl_narrow_char_codes_upstream"; M.api_check_acsl_narrow_char_codes_upstream cs
let api_is_same_behavior a b = mk "api_is_same_behavior"; M.api_is_same_behavior a b
let api_is_same_behavior_upstream a b = mk "api_is_same_behavior_upstream"; M.api_is_same_behavior_upstream a b
let api_merge_behavior o f = mk "api_merge_behavior"; M.api_merge_behavior o f
let api_merge_behavior_upstream o f = mk "api_merge_behavior_upstream"; M.api_merge_behavior_upstream o f
let api_merge_allocation a b = mk "api_merge_allocation"; M.api_merge_allocation a b
let api_check_def c = mk "api_check_def"; M.api_check_def c
let api_check_def_upstream c = mk "api_check_def_upstream"; M.api_check_def_upstream c
let api_implicit_int a b = mk "api_implicit_int"; M.api_implicit_int a b
let api_implicit_int_upstream a b = mk "api_implicit_int_upstream"; M.api_implicit_int_upstream a b
let api_arith_binop_type a b = mk "api_arith_binop_type"; M.api_arith_binop_type a b
let api_elab_cast x s d = mk "api_elab_cast"; M.api_elab_cast x s d
let api_run_cast c v = mk "api_run_cast"; M.api_run_cast c v
let api_type_ptr_sub a b = mk "api_type_ptr_sub"; M.api_type_ptr_sub a b
let api_type_ptr_sub_upstream a b = mk "api_type_ptr_sub_upstream"; M.api_type_ptr_sub_upstream a b
let api_lookup s n = mk "api_lookup"; M.api_lookup s n
let api_psubst v u p = mk "api_psubst"; M.api_psubst v u p
let api_label_ok k l = mk "api_label_ok"; M.api_label_ok k l
let api_default_label k = mk "api_default_label"; M.api_default_label k

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

let z = BigZ.of_int
let zs = BigZ.of_string
let fails = ref []
let fail msg = fails := msg :: !fails
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let reseed k = Random.init ((seed * 7919) + k)
let ri lo hi = lo + Random.int (hi - lo + 1)
let rz lo hi = z (ri lo hi)
let pick l = List.nth l (Random.int (List.length l))
let env0 = api_env_of_list []
let qz v = { qnum = v; qden = BigZ.one }

let all_ik = [ IBool; IChar; ISChar; IUChar; IShort; IUShort; IInt; IUInt; ILong; IULong; ILongLong; IULongLong ]

let ikind_of = function
  | "bool" -> IBool | "char" -> IChar | "schar" -> ISChar | "uchar" -> IUChar
  | "short" -> IShort | "ushort" -> IUShort | "int" -> IInt | "uint" -> IUInt
  | "long" -> ILong | "ulong" -> IULong | "llong" -> ILongLong | "ullong" -> IULongLong
  | s -> failwith ("ikind " ^ s)

let fkind_of = function "float" -> FFloat | "double" -> FDouble | s -> failwith ("fkind " ^ s)

(* Independent reference semantics (C99 6.3.1.2 / 6.3.1.3, x86_64). *)
let ik_bits = function
  | IBool | IChar | ISChar | IUChar -> 8
  | IShort | IUShort -> 16
  | IInt | IUInt -> 32
  | ILong | IULong | ILongLong | IULongLong -> 64

let ik_signed = function IChar | ISChar | IShort | IInt | ILong | ILongLong -> true | _ -> false

let ref_wrap k v =
  if k = IBool then (if BigZ.equal v BigZ.zero then BigZ.zero else BigZ.one)
  else
    let m = BigZ.shift_left BigZ.one (ik_bits k) in
    let r = BigZ.erem v m in
    if ik_signed k && BigZ.geq r (BigZ.shift_right m 1) then BigZ.sub r m else r

let ref_range k =
  if k = IBool then (BigZ.zero, BigZ.one)
  else if ik_signed k then
    let h = BigZ.shift_left BigZ.one (ik_bits k - 1) in
    (BigZ.neg h, BigZ.pred h)
  else (BigZ.zero, BigZ.pred (BigZ.shift_left BigZ.one (ik_bits k)))

let q_of_bits s n x =
  let n = BigZ.mul (z s) (zs n) in
  if x >= 0 then qz (BigZ.shift_left n x) else { qnum = n; qden = BigZ.shift_left BigZ.one (-x) }

(* ------------------------------------------------------------------ *)
(* 1. Oracle replay                                                    *)
(* ------------------------------------------------------------------ *)

type cands = {
  c_fold : fterm -> BigZ.t option;
  c_wrap : ikind -> BigZ.t -> BigZ.t;
  c_pxor : pred -> pred -> pred;
  c_coerce : ltarget -> cterm -> cterm;
}

let verified = { c_fold = api_fold; c_wrap = api_wrap; c_pxor = api_pxor; c_coerce = api_numeric_coerce }

let xor_operand = function
  | "T" -> PT
  | "F" -> PF
  | n -> PRel (RNe, TK (zs n), TK BigZ.zero)

let oracle_by_kind : (string, int) Hashtbl.t = Hashtbl.create 8

let oracle_replay c file =
  let ic = open_in file in
  let n = ref 0 and bad = ref 0 in
  let count k = Hashtbl.replace oracle_by_kind k (1 + try Hashtbl.find oracle_by_kind k with Not_found -> 0) in
  (try
     while true do
       let line = input_line ic in
       incr n;
       let ok =
         match String.split_on_char ' ' line with
         | [ "DIV"; a; b; q; r ] ->
             count "DIV";
             let a = zs a and b = zs b and q = zs q and r = zs r in
             let fe = FBin (FDiv, FK a, FK b) and fm = FBin (FMod, FK a, FK b) in
             BigZ.equal (api_teval env0 (TBin (ODiv, TK a, TK b))) q
             && BigZ.equal (api_teval env0 (TBin (OMod, TK a, TK b))) r
             && c.c_fold fe = Some q && c.c_fold fm = Some r
             && BigZ.equal (api_fsem (fun _ -> BigZ.zero) fe) q
         | [ "CAST_BOOL"; v; r ] ->
             count "CAST_BOOL";
             let v = zs v and r = zs r in
             BigZ.equal (c.c_wrap IBool v) r
             && api_qeq (api_denote (c.c_coerce ToInteger (CTCastI (IBool, v)))) (qz r)
             && api_run_cast (api_elab_cast true LInteger (LC (CInt IBool))) (VInt v) = Some (VInt r)
             && api_run_cast (api_elab_cast true LInteger LBoolean) (VInt v) = Some (VBool (BigZ.equal r BigZ.one))
         | [ "WRAP"; k; v; w ] ->
             count "WRAP";
             let k = ikind_of k and v = zs v and w = zs w in
             BigZ.equal (c.c_wrap k v) w
             && api_in_range k w
             && BigZ.leq (api_ik_min k) w && BigZ.leq w (api_ik_max k)
             && api_qeq (api_denote (c.c_coerce ToInteger (CTCastI (k, v)))) (qz w)
         | [ "XOR"; a; b; r ] ->
             count "XOR";
             api_peval env0 (c.c_pxor (xor_operand a) (xor_operand b)) = Some (r = "1")
         | [ "DNE"; m; e; r ] ->
             count "DNE";
             let ct = CTCastF (FDouble, api_c_literal FDouble (zs m) (zs e)) in
             let ne = not (api_qeq (api_denote (c.c_coerce ToReal ct)) (api_denote ct)) in
             ne = (r = "1")
         | [ "FDEQ"; m; e; r ] ->
             count "FDEQ";
             let f = api_denote (CTCastF (FFloat, api_c_literal FFloat (zs m) (zs e)))
             and d = api_denote (CTCastF (FDouble, api_c_literal FDouble (zs m) (zs e))) in
             api_qeq f d = (r = "1")
         | [ ("DBITS" | "FBITS") as tag; m; e; s; mant; x ] ->
             count tag;
             let fk = if tag = "DBITS" then FDouble else FFloat in
             let v = q_of_bits (int_of_string s) mant (int_of_string x) in
             api_qeq (api_denote (CTCastF (fk, api_c_literal fk (zs m) (zs e)))) v
             && api_qeq (api_denote (CTReal (api_suffixed_literal fk (zs m) (zs e)))) v
         | _ -> false
       in
       if not ok then incr bad
     done
   with End_of_file -> close_in ic);
  (!n, !bad)

(* ------------------------------------------------------------------ *)
(* Inductive definitions: finite monotonicity check of the step         *)
(* ------------------------------------------------------------------ *)

let window = List.init 7 (fun i -> i - 3)
let xwindow = List.init 13 (fun i -> i - 6)
let aeval x = function AX k -> BigZ.add (z x) k | AK c -> c

let rec hholds s x = function
  | HP a -> s (aeval x a)
  | HTrue -> true
  | HFalse -> false
  | HLe (a, b) -> BigZ.leq (aeval x a) (aeval x b)
  | HAnd (a, b) -> hholds s x a && hholds s x b
  | HOr (a, b) -> hholds s x a || hholds s x b
  | HXor (a, b) -> hholds s x a <> hholds s x b
  | HNot a -> not (hholds s x a)
  | HImp (a, b) -> (not (hholds s x a)) || hholds s x b
  | HIff (a, b) -> hholds s x a = hholds s x b
  | HIf (c, a, b) -> if hholds s x c then hholds s x a else hholds s x b

let rec derives s x c y =
  match c with
  | CP a -> BigZ.equal y (aeval x a)
  | CImp (h, c) -> hholds s x h && derives s x c y
  | CIf (h, c1, c2) -> if hholds s x h then derives s x c1 y else derives s x c2 y

let step cases s y = List.exists (fun c -> List.exists (fun x -> derives s x c y) xwindow) cases
let set_of mask v = let i = BigZ.to_int v + 3 in i >= 0 && i < 7 && (mask lsr i) land 1 = 1

(* Some S subset of S' (bit masks over the window) with step S not
   included in step S'. *)
let non_monotone cases tries =
  let found = ref false in
  for _ = 1 to tries do
    let m1 = Random.int 128 in
    let m2 = m1 lor Random.int 128 in
    if List.exists (fun y -> step cases (set_of m1) (z y) && not (step cases (set_of m2) (z y))) window then
      found := true
  done;
  !found

let non_monotone_exhaustive cases =
  let found = ref false in
  for m1 = 0 to 127 do
    for m2 = 0 to 127 do
      if m1 land m2 = m1 && not !found then
        if List.exists (fun y -> step cases (set_of m1) (z y) && not (step cases (set_of m2) (z y))) window then
          found := true
    done
  done;
  !found

(* Re-implementation of the corrected checker; [mut] checks if-conditions
   with the current polarity instead of Both (a mutant). *)
let rec chk_hyp mut p h =
  let var_ok = function Pos -> true | _ -> false in
  let inv = function Pos -> Neg | Neg -> Pos | Both -> Both in
  match h with
  | HP _ -> var_ok p
  | HTrue | HFalse | HLe _ -> true
  | HAnd (a, b) | HOr (a, b) -> chk_hyp mut p a && chk_hyp mut p b
  | HXor (a, b) | HIff (a, b) -> chk_hyp mut Both a && chk_hyp mut Both b
  | HNot a -> chk_hyp mut (inv p) a
  | HImp (a, b) -> chk_hyp mut (inv p) a && chk_hyp mut p b
  | HIf (c, a, b) -> chk_hyp mut (if mut then p else Both) c && chk_hyp mut p a && chk_hyp mut p b

let rec chk_concl mut = function
  | CP _ -> true
  | CImp (h, c) -> chk_hyp mut Pos h && chk_concl mut c
  | CIf (h, c1, c2) -> chk_hyp mut (if mut then Pos else Both) h && chk_concl mut c1 && chk_concl mut c2

let chk_def mut cases = List.for_all (chk_concl mut) cases

(* ------------------------------------------------------------------ *)
(* 2. Live-defect witnesses                                            *)
(* ------------------------------------------------------------------ *)

let beh name req asg al = { b_name = name; b_assumes = []; b_requires = req; b_post = []; b_assigns = asg; b_alloc = al }
let ind_concl_if = [ CIf (HP (AK BigZ.zero), CP (AK BigZ.one), CP (AK BigZ.zero)) ]
let ind_prem_if = [ CImp (HIf (HP (AX BigZ.zero), HFalse, HTrue), CP (AX BigZ.zero)) ]
let ind_prem_xor = [ CImp (HXor (HP (AX BigZ.zero), HTrue), CP (AX BigZ.zero)) ]

let witnesses () =
  let c01 = CTCastF (FDouble, api_c_literal FDouble BigZ.one (z (-1))) in
  let preserves f lt t = api_qeq (api_denote (f lt t)) (api_denote t) in
  let e3 = api_env_of_list [ z 3 ] in
  let xx = PRel (REq, TV 0, TV 0) in
  let fd a b op = FBin (op, FK (z a), FK (z b)) in
  let bo = beh 0 [ 1 ] (Writes []) AllocAny and bf = beh 0 [ 1 ] (Writes []) (Alloc ([ 7 ], [])) in
  let b2 = CTCastI (IBool, z 2) in
  let pi = CPtr (CInt IInt) and pc = CPtr (CInt IChar) in
  let inds = [ ind_concl_if; ind_prem_if; ind_prem_xor ] in
  [ ("bug_numeric_coerce_inexact_literal",
     (not (preserves api_numeric_coerce_upstream ToReal c01))
     && preserves api_numeric_coerce ToReal c01
     && (match api_numeric_coerce_upstream ToReal c01 with CTReal _ -> true | _ -> false));
    ("bug_pxor_true",
     api_peval e3 (api_pxor_upstream PT xx) = Some true
     && api_peval e3 (PXor (PT, xx)) = Some false
     && api_peval e3 (api_pxor PT xx) = Some false
     && api_peval e3 (api_pxor_upstream xx PT) = Some true
     && api_peval e3 (api_pxor xx PT) = Some false);
    ("bug_constfold_div_mod_euclid",
     api_fold_upstream (fd (-7) 2 FDiv) = FVal (Some (z (-4)))
     && api_fold_upstream (fd (-7) 2 FMod) = FVal (Some (z 1))
     && api_fold_upstream (fd 1 0 FDiv) = FCrash
     && api_fold (fd (-7) 2 FDiv) = Some (z (-3))
     && api_fold (fd (-7) 2 FMod) = Some (z (-1))
     && api_fold (fd 1 0 FDiv) = None
     && BigZ.equal (api_fsem (fun _ -> BigZ.zero) (fd (-7) 2 FDiv)) (z (-3)));
    ("bug_same_behavior_allocation",
     api_is_same_behavior_upstream bf bo
     && (match api_merge_behavior_upstream bo bf with r, false -> r.b_alloc = AllocAny | _ -> false)
     && (not (api_is_same_behavior bf bo))
     && match api_merge_behavior bo bf with r, false -> r.b_alloc = Alloc ([ 7 ], []) | _ -> false);
    ("bug_numeric_coerce_bool_cast",
     api_qeq (api_denote (api_numeric_coerce_upstream ToInteger b2)) (qz (z 2))
     && api_qeq (api_denote (api_numeric_coerce ToInteger b2)) (qz BigZ.one)
     && api_qeq (api_denote b2) (qz BigZ.one));
    ("bug_inductive_positivity_ite_xor",
     List.for_all api_check_def_upstream inds
     && List.for_all (fun c -> not (api_check_def c)) inds
     && List.for_all non_monotone_exhaustive inds);
    ("bug_ptr_minus_incompatible",
     api_type_ptr_sub_upstream pi pc = Some LInteger && api_type_ptr_sub pi pc = None
     && api_type_ptr_sub pi pi = Some LInteger);
    ("design_implicit_int_sign",
     api_implicit_int_upstream (CInt IInt) (CInt IULong)
     && api_in_range IInt (z (-1))
     && (not (api_in_range IULong (z (-1))))
     && not (api_implicit_int (CInt IInt) (CInt IULong))) ]

(* ------------------------------------------------------------------ *)
(* 3. Generators and sweeps                                            *)
(* ------------------------------------------------------------------ *)

let sweeps : (string * (int * int)) list ref = ref []
let record name (checks, refuted) = sweeps := (name, (checks, refuted)) :: !sweeps
let n_iter = 4000

let run_count k f =
  reseed k;
  let checks = ref 0 and refuted = ref 0 in
  for _ = 1 to n_iter do
    match f () with
    | None -> ()
    | Some ok -> incr checks; if not ok then incr refuted
  done;
  (!checks, !refuted)

(* -- terms and predicates -- *)
let rec gterm d =
  if d = 0 || Random.int 3 = 0 then (if Random.bool () then TK (rz (-9) 9) else TV (ri 0 2))
  else if Random.int 6 = 0 then TNeg (gterm (d - 1))
  else TBin (pick [ OAdd; OSub; OMul; ODiv; OMod ], gterm (d - 1), gterm (d - 1))

let rec gpred d =
  if d = 0 || Random.int 4 = 0 then
    match Random.int 5 with
    | 0 -> PT
    | 1 -> PF
    | _ -> PRel (pick [ REq; RNe; RLt; RLe; RGt; RGe ], gterm 1, gterm 1)
  else
    let a = gpred (d - 1) and b = gpred (d - 1) in
    match Random.int 7 with
    | 0 -> PAnd (a, b)
    | 1 -> POr (a, b)
    | 2 -> PXor (a, b)
    | 3 -> PNot a
    | 4 -> PImp (a, b)
    | 5 -> PIff (a, b)
    | _ -> PIf (gpred (d - 1), a, b)

let genv () = List.init 3 (fun _ -> rz (-5) 5)

let smart_sweep k smart raw =
  run_count k (fun () ->
      let e = api_env_of_list (genv ()) in
      let a = gpred 2 and b = gpred 2 in
      Some (api_peval e (smart a b) = api_peval e (raw a b)))

(* -- folded terms -- *)
let fbops = [ FAdd; FSub; FMul; FDiv; FMod; FBAnd; FBOr; FBXor; FShl; FShr; FEq; FNe; FLe; FGe; FLt; FGt; FLAnd; FLOr ]

let rec gfterm d =
  if d = 0 || Random.int 4 = 0 then (if Random.int 10 = 0 then FVar (ri 0 1) else FK (rz (-9) 9))
  else if Random.int 7 = 0 then FUn (pick [ FNeg; FBNot; FLNot ], gfterm (d - 1))
  else
    let op = pick fbops in
    FBin (op, gfterm (d - 1), if op = FShl || op = FShr then FK (rz (-2) 6) else gfterm (d - 1))

let fold_sweep k fold =
  run_count k (fun () ->
      let t = gfterm 3 in
      let e = let a = rz (-9) 9 and b = rz (-9) 9 in fun n -> if n = 0 then a else b in
      match fold t with Some v -> Some (BigZ.equal (api_fsem e t) v) | None -> None)

let fold_upstream_sweep k =
  run_count k (fun () ->
      let t = gfterm 3 in
      match api_fold_upstream t with
      | FVal (Some v) -> Some (BigZ.equal (api_fsem (fun _ -> BigZ.zero) t) v)
      | FCrash -> Some false
      | FVal None -> None)

(* -- coerced terms -- *)
let lits = [ (1, -1); (5, -1); (25, -2); (3, -1); (1, 0); (7, -3); (1, 1); (125, -3); (16777217, 0); (1, -7) ]

let glit () =
  let m, e = pick lits in
  let fk = pick [ FFloat; FDouble; FLongDouble ] in
  if Random.int 4 = 0 then api_suffixed_literal fk (z m) (z e) else api_c_literal fk (z m) (z e)

let rec gcterm d =
  match Random.int 5 with
  | 0 -> CTInt (rz (-300) 300)
  | 1 -> CTReal (glit ())
  | 2 -> CTCastI (pick all_ik, if Random.bool () then rz (-3) 300 else rz (-70000) 70000)
  | 3 -> CTCastF (pick [ FFloat; FDouble ], glit ())
  | _ -> if d = 0 then CTInt (rz 0 9) else CTCoerce (gcterm (d - 1))

let coerce_sweep k coerce =
  run_count k (fun () ->
      let t = gcterm 2 and lt = if Random.bool () then ToInteger else ToReal in
      Some (api_qeq (api_denote (coerce lt t)) (api_denote t)))

(* -- behaviors -- *)
let gsub l = List.filter (fun _ -> Random.bool ()) l
let galloc () = if Random.int 3 = 0 then AllocAny else Alloc (gsub [ 7; 8 ], gsub [ 7; 8 ])

let gbeh () =
  { b_name = ri 0 1; b_assumes = gsub [ 1; 2 ]; b_requires = gsub [ 1; 2; 3 ];
    b_post = gsub [ (0, 1); (0, 2); (1, 1) ]; b_assigns = (if Random.int 3 = 0 then WritesAny else Writes (gsub [ 4; 5 ]));
    b_alloc = galloc () }

let perturb b =
  match Random.int 5 with
  | 0 -> b
  | 1 -> { b with b_alloc = galloc () }
  | 2 -> { b with b_requires = gsub [ 1; 2; 3 ] }
  | 3 -> { b with b_assigns = (if Random.bool () then WritesAny else Writes (gsub [ 4; 5 ])) }
  | _ -> gbeh ()

let frees = function AllocAny -> [] | Alloc (f, _) -> f
let allocs = function AllocAny -> [] | Alloc (_, a) -> a
let sub l1 l2 = List.for_all (fun x -> List.mem x l2) l1

let clauses_in b r =
  sub b.b_assumes r.b_assumes && sub b.b_requires r.b_requires && sub b.b_post r.b_post
  && sub (frees b.b_alloc) (frees r.b_alloc) && sub (allocs b.b_alloc) (allocs r.b_alloc)

let merge_sweep k merge =
  run_count k (fun () ->
      let o = gbeh () in
      let f = { (perturb o) with b_name = o.b_name } in
      match merge o f with r, false -> Some (clauses_in o r && clauses_in f r) | _, true -> None)

let same_sweep k same =
  run_count k (fun () -> let a = gbeh () in let b = perturb a in Some (same a b = (a = b)))

let merge_alloc_sweep k =
  run_count k (fun () ->
      let a = galloc () and b = galloc () in
      match api_merge_allocation a b with
      | m, false ->
          Some (sub (frees a) (frees m) && sub (frees b) (frees m) && sub (allocs a) (allocs m) && sub (allocs b) (allocs m))
      | _, true -> None)

(* -- inductive definitions -- *)
let garg () = if Random.int 3 = 0 then AK (rz (-2) 2) else AX (rz (-2) 2)

let rec ghyp d =
  if d = 0 then (match Random.int 5 with 0 -> HTrue | 1 -> HFalse | 2 -> HLe (garg (), garg ()) | _ -> HP (garg ()))
  else
    let a = ghyp (d - 1) and b = ghyp (d - 1) in
    match Random.int 9 with
    | 0 -> HAnd (a, b)
    | 1 -> HOr (a, b)
    | 2 | 3 -> HXor (a, b)
    | 4 -> HNot a
    | 5 -> HImp (a, b)
    | 6 -> HIff (a, b)
    | _ -> HIf (ghyp (d - 1), a, b)

let rec gconcl d =
  if d = 0 then CP (garg ())
  else
    match Random.int 3 with
    | 0 -> CP (garg ())
    | 1 -> CImp (ghyp (ri 0 2), gconcl (d - 1))
    | _ -> CIf (ghyp (ri 0 1), gconcl (d - 1), gconcl (d - 1))

let gcases () = List.init (ri 1 2) (fun _ -> gconcl 2)

let check_def_sweep k check =
  reseed k;
  let checks = ref 0 and refuted = ref 0 in
  for _ = 1 to 1500 do
    let cases = gcases () in
    if check cases then begin
      incr checks;
      if non_monotone cases 24 then incr refuted
    end
  done;
  (!checks, !refuted)

let reimpl_sweep k =
  run_count k (fun () -> let c = gcases () in Some (chk_def false c = api_check_def c))

(* -- C types -- *)
let rec gctype d =
  match Random.int (if d = 0 then 3 else 6) with
  | 0 -> CInt (pick all_ik)
  | 1 -> CFloat (pick [ FFloat; FDouble ])
  | 2 -> CVoid
  | 3 | 4 -> CPtr (gctype (d - 1))
  | _ -> CArray (gctype (d - 1), if Random.bool () then None else Some (rz 1 4))

let pointee = function CPtr u | CArray (u, _) -> Some u | _ -> None

let ptr_sweep k f =
  run_count k (fun () ->
      let a = gctype 2 in
      let b = if Random.int 3 = 0 then (match a with CPtr u -> CArray (u, None) | t -> t) else gctype 2 in
      match f a b with
      | Some _ -> Some (match (pointee a, pointee b) with Some u, Some v -> u = v | _ -> false)
      | None -> None)

let gint_ctype () =
  match Random.int 6 with
  | 0 -> CEnum (pick all_ik)
  | 1 ->
      let k = pick (List.filter (fun k -> k <> IBool) all_ik) in
      CBitField (k, rz 1 (ik_bits k))
  | 2 -> pick [ CFloat FDouble; CPtr (CInt IInt); CVoid ]
  | _ -> CInt (pick all_ik)

let range = function
  | CInt k | CEnum k -> Some (api_ik_min k, api_ik_max k)
  | CBitField (k, w) ->
      let w = BigZ.to_int w in
      if BigZ.lt (api_ik_min k) BigZ.zero then
        Some (BigZ.neg (BigZ.shift_left BigZ.one (w - 1)), BigZ.pred (BigZ.shift_left BigZ.one (w - 1)))
      else Some (BigZ.zero, BigZ.pred (BigZ.shift_left BigZ.one w))
  | _ -> None

let implicit_sweep k f =
  run_count k (fun () ->
      let a = gint_ctype () and b = gint_ctype () in
      if not (f a b) then None
      else
        match (range a, range b) with
        | Some (lo1, hi1), Some (lo2, hi2) ->
            let inside v = BigZ.leq lo2 v && BigZ.leq v hi2 in
            let samples = [ lo1; hi1; BigZ.max lo1 (BigZ.min hi1 BigZ.zero); BigZ.max lo1 (BigZ.min hi1 BigZ.minus_one) ] in
            Some (List.for_all inside samples)
        | _ -> Some false)

(* -- logic types and unification -- *)
let rec gltype d =
  if d = 0 then pick [ LInteger; LReal; LBoolean; LC (CInt IInt); LVar 0; LVar 1; LVar 2 ]
  else
    match Random.int 6 with
    | 0 -> LSet (gltype (d - 1))
    | 1 -> LApp (ri 0 1, List.init (ri 0 2) (fun _ -> gltype (d - 1)))
    | 2 -> LArrow (List.init (ri 1 2) (fun _ -> gltype (d - 1)), gltype (d - 1))
    | _ -> gltype 0

let rec instantiate t =
  match t with
  | LVar _ when Random.bool () -> gltype 1
  | LSet u -> LSet (instantiate u)
  | LApp (f, l) -> LApp (f, List.map instantiate l)
  | LArrow (l, r) -> LArrow (List.map instantiate l, instantiate r)
  | t -> t

let unify_sweep k unify =
  run_count k (fun () ->
      let a = gltype 2 in
      let b = if Random.int 3 = 0 then gltype 2 else instantiate a in
      match unify a b with
      | Some s -> Some (api_apply_subst s a = api_apply_subst s b && api_is_instance a b)
      | None -> Some (not (api_is_instance a b)))

(* -- arithmetic result types -- *)
let rec prom = function
  | LInteger -> Some `I
  | LReal -> Some `R
  | LC (CInt _ | CEnum _ | CBitField _) -> Some `I
  | LC (CFloat _) -> Some `R
  | LSet u -> (match prom u with Some _ -> Some `S | None -> None)
  | _ -> None

let expect_binop a b =
  match (prom a, prom b) with
  | Some `I, Some `I -> Some LInteger
  | Some (`I | `R), Some (`I | `R) -> Some LReal
  | _ -> None

let gat () =
  pick [ LInteger; LReal; LBoolean; LC (CInt (pick all_ik)); LC (CFloat FFloat); LC (CEnum IInt); LC (CPtr (CInt IInt));
         LSet LInteger; LVar 0; LC (CBitField (IUInt, z 3)) ]

(* -- scoping and substitution -- *)
let gassoc () = List.init (ri 0 4) (fun _ -> (ri 0 4, ri 0 50))

let lookup_ref s n =
  match List.assoc_opt n s.locals with
  | Some i -> Some (BLogic i)
  | None -> (match List.assoc_opt n s.cvars with Some i -> Some (BC i) | None -> None)

let set_nth l v x = List.mapi (fun i y -> if i = v then x else y) l

let all_labels = [ LHere; LOld; LPre; LPost; LLoopEntry; LLoopCurrent; LInit ]
let all_kinds = [ KRequires; KAssumes; KEnsures; KAssigns; KExits; KAssert; KLoopInvariant; KLemma ]

let run_sweeps () =
  let up name r = record (name ^ "_upstream") r in
  record "wrap" (run_count 1 (fun () ->
      let k = pick all_ik and v = BigZ.add (rz (-70000) 70000) (BigZ.shift_left (rz (-3) 3) (ri 0 70)) in
      let w = api_wrap k v in
      Some (BigZ.equal w (ref_wrap k v) && api_in_range k w
            && (not (api_in_range k v) || BigZ.equal w v)
            && (BigZ.equal (api_ik_min k) (fst (ref_range k)) && BigZ.equal (api_ik_max k) (snd (ref_range k))))));
  record "pand" (smart_sweep 2 api_pand (fun a b -> PAnd (a, b)));
  record "por" (smart_sweep 3 api_por (fun a b -> POr (a, b)));
  record "pxor" (smart_sweep 4 api_pxor (fun a b -> PXor (a, b)));
  up "pxor" (smart_sweep 4 api_pxor_upstream (fun a b -> PXor (a, b)));
  record "pimplies" (smart_sweep 5 api_pimplies (fun a b -> PImp (a, b)));
  record "piff" (smart_sweep 6 api_piff (fun a b -> PIff (a, b)));
  record "pif" (run_count 7 (fun () ->
      let e = api_env_of_list (genv ()) in
      let c = gpred 1 and a = gpred 2 and b = gpred 2 in
      Some (api_peval e (api_pif c a b) = api_peval e (PIf (c, a, b)))));
  record "pnot" (run_count 8 (fun () ->
      let e = api_env_of_list (genv ()) in
      let a = gpred 2 in
      Some (api_peval e (api_pnot a) = Option.map not (api_peval e a))));
  record "pforall_pexists" (run_count 9 (fun () ->
      let vs = List.init (ri 0 2) (fun _ -> ri 0 2) and p = gpred 1 in
      let fa = api_pforall vs p and ex = api_pexists vs p in
      Some ((if vs = [] || p = PT then fa = p else fa = PForall (vs, p))
            && if vs = [] || p = PF then ex = p else ex = PExists (vs, p))));
  record "teval_peval" (run_count 10 (fun () ->
      let l = genv () in
      let e = api_env_of_list l in
      let a = gterm 2 and b = gterm 2 in
      let va = api_teval e a and vb = api_teval e b in
      Some (api_peval e (PRel (RLt, a, b)) = Some (BigZ.lt va vb)
            && BigZ.equal (api_teval e (TBin (ODiv, a, b))) (if BigZ.equal vb BigZ.zero then BigZ.zero else BigZ.div va vb)
            && BigZ.equal (api_teval e (TBin (OMod, a, b))) (if BigZ.equal vb BigZ.zero then va else BigZ.rem va vb))));
  record "fold" (fold_sweep 11 api_fold);
  up "fold" (fold_upstream_sweep 11);
  record "numeric_coerce" (coerce_sweep 12 api_numeric_coerce);
  up "numeric_coerce" (coerce_sweep 12 api_numeric_coerce_upstream);
  record "is_same_behavior" (same_sweep 13 api_is_same_behavior);
  up "is_same_behavior" (same_sweep 13 api_is_same_behavior_upstream);
  record "merge_behavior" (merge_sweep 14 api_merge_behavior);
  up "merge_behavior" (merge_sweep 14 api_merge_behavior_upstream);
  record "merge_allocation" (merge_alloc_sweep 15);
  record "check_def" (check_def_sweep 16 api_check_def);
  up "check_def" (check_def_sweep 16 api_check_def_upstream);
  record "check_def_reimpl" (reimpl_sweep 17);
  record "implicit_int" (implicit_sweep 18 api_implicit_int);
  up "implicit_int" (implicit_sweep 18 api_implicit_int_upstream);
  record "type_ptr_sub" (ptr_sweep 19 api_type_ptr_sub);
  up "type_ptr_sub" (ptr_sweep 19 api_type_ptr_sub_upstream);
  record "unify" (unify_sweep 20 api_unify);
  record "arith_binop_type" (run_count 21 (fun () ->
      let a = gat () and b = gat () in Some (api_arith_binop_type a b = expect_binop a b)));
  record "elab_run_cast" (run_count 22 (fun () ->
      let k = pick all_ik and v = rz (-70000) 70000 in
      Some (api_run_cast (api_elab_cast true LInteger (LC (CInt k))) (VInt v) = Some (VInt (ref_wrap k v))
            && api_elab_cast false LInteger (LC (CInt k)) = EError
            && api_run_cast (api_elab_cast false LInteger LBoolean) (VInt v) = Some (VBool (not (BigZ.equal v BigZ.zero)))
            && api_elab_cast true LReal LInteger = ETruncate
            && api_elab_cast false LReal LInteger = EError
            && api_elab_cast false (LC (CFloat FDouble)) LInteger = EError
            && api_elab_cast false LBoolean LInteger = EError
            && api_elab_cast false LInteger LReal = ENoop)));
  record "lookup" (run_count 23 (fun () ->
      let s = { locals = gassoc (); cvars = gassoc () } and n = ri 0 4 in
      Some (api_lookup s n = lookup_ref s n)));
  record "psubst" (run_count 24 (fun () ->
      let l = genv () and v = ri 0 2 and u = gterm 1 and p = gpred 2 in
      let e = api_env_of_list l in
      let l' = set_nth l v (api_teval e u) in
      Some (api_peval e (api_psubst v u p) = api_peval (api_env_of_list l') p)));
  record "labels" (
      let checks = ref 0 and refuted = ref 0 in
      let check ok = incr checks; if not ok then incr refuted in
      List.iter (fun k ->
          check (k = KLemma || api_label_ok k (api_default_label k));
          check (List.exists (fun l -> api_label_ok k l) all_labels))
        all_kinds;
      check (not (api_label_ok KLemma LHere));
      check (api_label_ok KLemma LInit);
      check (api_label_ok KAssert LLoopEntry);
      check (not (api_label_ok KAssert LOld));
      check (not (api_label_ok KLoopInvariant LOld));
      check (not (api_label_ok KRequires LOld));
      check (not (api_label_ok KRequires LPost));
      check (api_label_ok KEnsures LOld);
      check (api_label_ok KEnsures LPost);
      check (not (api_label_ok KLemma LPre));
      check (api_label_ok KLoopInvariant LLoopEntry);
      check (not (api_label_ok KEnsures LLoopEntry));
      (!checks, !refuted));
  record "is_exact_float" (run_count 25 (fun () ->
      let lr = api_c_literal FDouble (rz 1 9) (z (-1)) in
      let ok = (not (api_is_exact_float lr)) || api_qeq lr.r_lit lr.r_nearest in
      let ls = api_suffixed_literal FDouble (rz 1 9) (z (-1)) in
      Some (ok && api_is_exact_float ls)));
  up "is_exact_float" (run_count 25 (fun () ->
      let lr = api_c_literal FDouble (z 1) (z (-1)) in
      Some ((not (api_is_exact_float_upstream lr)) || api_qeq lr.r_lit lr.r_nearest)));
  record "truncate_int_width" (run_count 26 (fun () ->
      let k = pick all_ik in
      let is_b = (k = IBool) in
      let s = ik_signed k and b = z (ik_bits k) in
      let v = rz (-300) 300 in
      let v', fl = api_truncate_int_width is_b s b v in
      Some (api_fits_in_int_width is_b s b v'
            && BigZ.equal v' (ref_wrap k v)
            && fl = not (api_fits_in_int_width is_b s b v))));
  up "truncate_int_width" (run_count 26 (fun () ->
      let v = z (ri 2 256) in
      let v', _ = api_truncate_int_width_upstream true false (z 8) v in
      Some (not (api_fits_in_int_width_upstream true false (z 8) (z 2))
            && BigZ.equal v' BigZ.one)));
  record "acsl_char_typing" (run_count 27 (fun () ->
      let w = api_type_acsl_wchar true (z 32) [ zs "4294967295" ] in
      let n_bad = not (api_check_acsl_narrow_char_codes [ z (ri 256 512) ]) in
      let n_ok = api_check_acsl_narrow_char_codes [ z (ri 0 255) ] in
      Some (BigZ.equal w (z (-1)) && n_bad && n_ok)));
  up "acsl_char_typing" (run_count 27 (fun () ->
      let w = api_type_acsl_wchar_upstream [ zs "4294967295" ] in
      let n_ok = api_check_acsl_narrow_char_codes_upstream [ z 256 ] in
      Some (api_fits_in_int_width false true (z 32) w && not n_ok)))

(* ------------------------------------------------------------------ *)
(* 4. Mutants                                                          *)
(* ------------------------------------------------------------------ *)

let mutants oracle =
  let caught_by_sweep (c, r) = c > 0 && r > 0 in
  let oracle_catches c = snd (oracle_replay c oracle) > 0 in
  let fold_euclid t = match api_fold_upstream t with FVal v -> v | FCrash -> None in
  let wrap_off_by_one k v =
    if k = IBool then api_wrap k v
    else
      let m = BigZ.shift_left BigZ.one (ik_bits k) in
      let r = BigZ.erem v m in
      if ik_signed k && BigZ.gt r (BigZ.succ (api_ik_max k)) then BigZ.sub r m else r
  in
  let coerce_bool_255 lt t =
    match t with
    | CTCastI (IBool, v) when BigZ.leq BigZ.zero v && BigZ.leq v (z 255) -> CTInt v
    | _ -> api_numeric_coerce lt t
  in
  let unify_drop a b = match api_unify a b with Some (_ :: s) -> Some s | r -> r in
  [ ("fold_euclidean_division", caught_by_sweep (fold_sweep 11 fold_euclid) && oracle_catches { verified with c_fold = fold_euclid });
    ("pxor_upstream_as_verified",
     caught_by_sweep (smart_sweep 4 api_pxor_upstream (fun a b -> PXor (a, b)))
     && oracle_catches { verified with c_pxor = api_pxor_upstream });
    ("fits_in_int_bool_255",
     caught_by_sweep (coerce_sweep 12 coerce_bool_255) && oracle_catches { verified with c_coerce = coerce_bool_255 });
    ("exact_float_without_value_check",
     caught_by_sweep (coerce_sweep 12 api_numeric_coerce_upstream)
     && oracle_catches { verified with c_coerce = api_numeric_coerce_upstream });
    ("check_def_if_condition_not_both", caught_by_sweep (check_def_sweep 16 (chk_def true)));
    ("is_same_behavior_without_allocation", caught_by_sweep (merge_sweep 14 api_merge_behavior_upstream));
    ("ptr_sub_without_compatibility", caught_by_sweep (ptr_sweep 19 api_type_ptr_sub_upstream));
    ("wrap_off_by_one", oracle_catches { verified with c_wrap = wrap_off_by_one });
    ("implicit_int_size_rule", caught_by_sweep (implicit_sweep 18 api_implicit_int_upstream));
    ("unify_drop_binding", caught_by_sweep (unify_sweep 20 unify_drop)) ]

(* ------------------------------------------------------------------ *)
(* 5. Model side of Part D                                             *)
(* ------------------------------------------------------------------ *)

let atom_p = PRel (RLt, TK (z 1), TK (z 2))
let atom_q = PRel (REq, TK (z 3), TK (z 4))
let d_inputs = [ ("T", PT); ("F", PF); ("p", atom_p); ("q", atom_q); ("np", PNot atom_p) ]
let js s = "\"" ^ String.escaped s ^ "\""

let rec shape p =
  match p with
  | PT -> js "T"
  | PF -> js "F"
  | _ when p = atom_p -> js "p"
  | _ when p = atom_q -> js "q"
  | PNot a -> Printf.sprintf "[\"not\",%s]" (shape a)
  | PAnd (a, b) -> Printf.sprintf "[\"and\",%s,%s]" (shape a) (shape b)
  | POr (a, b) -> Printf.sprintf "[\"or\",%s,%s]" (shape a) (shape b)
  | PXor (a, b) -> Printf.sprintf "[\"xor\",%s,%s]" (shape a) (shape b)
  | PImp (a, b) -> Printf.sprintf "[\"imp\",%s,%s]" (shape a) (shape b)
  | PIff (a, b) -> Printf.sprintf "[\"iff\",%s,%s]" (shape a) (shape b)
  | PIf (c, a, b) -> Printf.sprintf "[\"if\",%s,%s,%s]" (shape c) (shape a) (shape b)
  | _ -> js "other"

let model_connectives () =
  let rows = ref [] in
  let add op a b ver up = rows := Printf.sprintf "[%s,%s,%s,%s,%s]" (js op) (js a) (js b) (shape ver) (shape up) :: !rows in
  List.iter
    (fun (na, a) ->
      add "not" na "-" (api_pnot a) (api_pnot a);
      List.iter
        (fun (nb, b) ->
          add "and" na nb (api_pand a b) (api_pand a b);
          add "or" na nb (api_por a b) (api_por a b);
          add "xor" na nb (api_pxor a b) (api_pxor_upstream a b);
          add "imp" na nb (api_pimplies a b) (api_pimplies a b);
          add "iff" na nb (api_piff a b) (api_piff a b);
          add "if" na nb (api_pif atom_p a b) (api_pif atom_p a b))
        d_inputs)
    d_inputs;
  String.concat "," (List.rev !rows)

let fbop_of = function
  | "add" -> FAdd | "sub" -> FSub | "mul" -> FMul | "div" -> FDiv | "mod" -> FMod
  | "band" -> FBAnd | "bor" -> FBOr | "bxor" -> FBXor | "shl" -> FShl | "shr" -> FShr
  | "eq" -> FEq | "ne" -> FNe | "le" -> FLe | "ge" -> FGe | "lt" -> FLt | "gt" -> FGt
  | "land" -> FLAnd | "lor" -> FLOr
  | s -> failwith ("fbop " ^ s)

let fuop_of = function "neg" -> FNeg | "bnot" -> FBNot | "lnot" -> FLNot | s -> failwith ("fuop " ^ s)

let rec parse_fterm = function
  | "K" :: n :: rest -> (FK (zs n), rest)
  | "U" :: op :: rest -> let a, rest = parse_fterm rest in (FUn (fuop_of op, a), rest)
  | "B" :: op :: rest ->
      let a, rest = parse_fterm rest in
      let b, rest = parse_fterm rest in
      (FBin (fbop_of op, a, b), rest)
  | _ -> failwith "parse_fterm"

let describe = function
  | CTInt v -> Printf.sprintf "[\"int\",%s]" (js (BigZ.to_string v))
  | CTReal r ->
      let q = api_denote (CTReal r) in
      Printf.sprintf "[\"real\",%s,%s]" (js (BigZ.to_string q.qnum)) (js (BigZ.to_string q.qden))
  | CTCoerce _ -> "[\"coerce\"]"
  | _ -> "[\"other\"]"

let model_beh = function
  | [ "B"; name; req; asg; al ] ->
      let n () = int_of_string (String.sub al 1 (String.length al - 1)) in
      let alloc = match al.[0] with 'F' -> Alloc ([ n () ], []) | 'L' -> Alloc ([], [ n () ]) | _ -> AllocAny in
      beh (int_of_string name) [ int_of_string req ] (if asg = "WA" then WritesAny else Writes []) alloc
  | _ -> failwith "behavior"

let model_cases file =
  let folds = ref [] and coerces = ref [] and sames = ref [] in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | "FOLD" :: toks ->
           let t, _ = parse_fterm toks in
           let up = match api_fold_upstream t with FCrash -> js "crash" | FVal None -> "null" | FVal (Some v) -> js (BigZ.to_string v) in
           let ver = match api_fold t with None -> "null" | Some v -> js (BigZ.to_string v) in
           folds := Printf.sprintf "[%s,%s,%s]" (js line) up ver :: !folds
       | [ "COERCE"; "CI"; k; v ] ->
           let t = CTCastI (ikind_of k, zs v) in
           coerces :=
             Printf.sprintf "[%s,%s,%s]" (js line) (describe (api_numeric_coerce_upstream ToInteger t))
               (describe (api_numeric_coerce ToInteger t))
             :: !coerces
       | [ "COERCE"; "CF"; fk; m; e ] ->
           let fk = fkind_of fk in
           let t = CTCastF (fk, api_c_literal fk (zs m) (zs e)) in
           coerces :=
             Printf.sprintf "[%s,%s,%s]" (js line) (describe (api_numeric_coerce_upstream ToReal t))
               (describe (api_numeric_coerce ToReal t))
             :: !coerces
       | "SAME" :: toks ->
           let rec split n l = if n = 0 then ([], l) else match l with x :: r -> let a, b = split (n - 1) r in (x :: a, b) | [] -> ([], []) in
           let b1, b2 = split 5 toks in
           let b1 = model_beh b1 and b2 = model_beh b2 in
           sames :=
             Printf.sprintf "[%s,%b,%b]" (js line) (api_is_same_behavior_upstream b1 b2) (api_is_same_behavior b1 b2)
             :: !sames
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  Printf.sprintf "{\"connectives\":[%s],\"fold\":[%s],\"coerce\":[%s],\"same_behavior\":[%s]}" (model_connectives ())
    (String.concat "," (List.rev !folds))
    (String.concat "," (List.rev !coerces))
    (String.concat "," (List.rev !sames))

(* ------------------------------------------------------------------ *)
(* Main                                                                *)
(* ------------------------------------------------------------------ *)

let () =
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oracle = Sys.getenv "DIFF_ORACLE_FILE" in
  let cases = Sys.getenv "DIFF_PARTD_IN" in
  (* 1 *)
  let n_or, bad_or = oracle_replay verified oracle in
  let kinds = Hashtbl.fold (fun k v acc -> Printf.sprintf "%s:%d" (js k) v :: acc) oracle_by_kind [] in
  if bad_or > 0 then fail (Printf.sprintf "oracle replay: %d / %d lines disagree" bad_or n_or);
  Printf.printf "[diff-E] oracle replay: %d lines, %d disagreements\n" n_or bad_or;
  (* 2 *)
  let wit = witnesses () in
  List.iter (fun (id, ok) -> if not ok then fail (id ^ ": model witness check failed")) wit;
  (* 3 *)
  run_sweeps ();
  let sweeps_l = List.rev !sweeps in
  List.iter
    (fun (name, (checks, refuted)) ->
      let is_up = String.length name > 9 && String.sub name (String.length name - 9) 9 = "_upstream" in
      if checks = 0 then fail ("sweep " ^ name ^ " made no check");
      if (not is_up) && refuted > 0 then fail (Printf.sprintf "sweep %s: %d refutations of a verified operation" name refuted))
    sweeps_l;
  (* 4 *)
  let muts = mutants oracle in
  List.iter (fun (m, caught) -> if not caught then fail ("mutant survived: " ^ m)) muts;
  (* 5 *)
  let model_d = model_cases cases in
  let ops = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) used []) in
  let total_checks = List.fold_left (fun acc (_, (c, _)) -> acc + c) 0 sweeps_l in
  let oc = open_out out in
  Printf.fprintf oc
    "{\"oracle_lines\":%d,\"oracle_disagreements\":%d,\"oracle_kinds\":{%s},\"witnesses\":{%s},\"sweeps\":{%s},\"sweep_checks\":%d,\"mutants\":{%s},\"mutants_caught\":%d,\"mutants_total\":%d,\"ops_called\":[%s],\"model_d\":%s,\"failures\":[%s]}\n"
    n_or bad_or (String.concat "," (List.sort compare kinds))
    (String.concat "," (List.map (fun (id, ok) -> Printf.sprintf "%s:%b" (js id) ok) wit))
    (String.concat ","
       (List.map (fun (k, (c, r)) -> Printf.sprintf "%s:{\"checks\":%d,\"refuted\":%d}" (js k) c r) sweeps_l))
    total_checks
    (String.concat "," (List.map (fun (m, ok) -> Printf.sprintf "%s:%b" (js m) ok) muts))
    (List.length (List.filter snd muts)) (List.length muts)
    (String.concat "," (List.map js ops))
    model_d
    (String.concat "," (List.map js (List.rev !fails)));
  close_out oc;
  Printf.printf "[diff-E] %d sweep checks, %d/%d mutants caught, %d operations called, %d failures\n" total_checks
    (List.length (List.filter snd muts)) (List.length muts) (List.length ops) (List.length !fails);
  if !fails <> [] then (List.iter (fun f -> Printf.printf "[diff-E] FAIL %s\n" f) (List.rev !fails); exit 1)
