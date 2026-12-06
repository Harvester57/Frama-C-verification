(* Differential probe of RichEngine_core (Rocq extraction).

   One corpus of programs, written once as RichEngine_core ASTs, is
   - printed as C99 (the oracle file and the seeded snippets), compiled by
     gcc and clang and executed on every input of its argument ranges;
   - analyzed by the extracted [rich_analyze];
   - analyzed by live Frama-C Eva (default domains, and with the octagon
     domain through calls) on the same C text;
   - analyzed, where its AST allows it, by the extracted Engine_core.

   Stages (first command-line argument):
     gen-oracle  FILE          print the C99 oracle
     gen-snippets FILE         print the seeded snippets (DIFF_SEED, DIFF_RANDOM_CASES)
     count SET                 print the number of programs of SET (oracle | snip)
     check                     compare everything and write DIFF_OUT

   This file contains no Frama-C API call: Eva is run by run_diff.sh and its
   logs are read here. *)

module BigZ = Z
module R = Rich_engine_core_rocq
module E = Engine_core_rocq

type unop = R.mini_unop = MUnotbool | MUnotint | MUneg | MUabsfloat

type binop = R.mini_binop =
  | MBadd | MBsub | MBmul | MBdiv | MBmod | MBand | MBor | MBxor | MBshl | MBshr
  | MBeq | MBne | MBlt | MBgt | MBle | MBge

type rtype = R.rtype =
  | RTvoid | RTi8 | RTu8 | RTi16 | RTu16 | RTi32 | RTu32 | RTi64 | RTu64 | RTf32 | RTf64
  | RTptr of rtype
  | RTarray of rtype * BigZ.t
  | RTstruct of BigZ.t
  | RTunion of BigZ.t

type rexpr = R.rexpr =
  | REint of BigZ.t * rtype
  | REfloat of BigZ.t * rtype
  | REtemp of BigZ.t * rtype
  | REvar of BigZ.t * rtype
  | REderef of rexpr * rtype
  | REaddrof of rexpr * rtype
  | REfield of rexpr * BigZ.t * rtype
  | REunop of unop * rexpr * rtype
  | REbinop of binop * rexpr * rexpr * rtype
  | REcast of rexpr * rtype
  | REindex of rexpr * rexpr * rtype

type rstmt = R.rstmt =
  | RSskip
  | RSassign of rexpr * rexpr
  | RSset of BigZ.t * rexpr
  | RScall of BigZ.t option * BigZ.t * rexpr list
  | RSseq of rstmt * rstmt
  | RSif of rexpr * rstmt * rstmt
  | RSloop of rstmt * rstmt
  | RSwhile of rexpr * rstmt
  | RSdowhile of rexpr * rstmt
  | RSfor of rstmt * rexpr * rstmt * rstmt
  | RSbreak
  | RScontinue
  | RSreturn of rexpr option
  | RSswitch of rexpr * rcases

and rcases = R.rcases = RCnil | RCcons of BigZ.t option * rstmt * rcases

let z = BigZ.of_int
let zi = BigZ.to_int

(* ------------------------------------------------------------------ *)
(* Typed construction (C99 typing rules on the supported subset)       *)
(* ------------------------------------------------------------------ *)

let rty = function
  | REint (_, t) | REfloat (_, t) | REtemp (_, t) | REvar (_, t) | REderef (_, t)
  | REaddrof (_, t) | REfield (_, _, t) | REunop (_, _, t) | REbinop (_, _, _, t)
  | REcast (_, t) | REindex (_, _, t) -> t

let is_ptr = function RTptr _ | RTarray _ -> true | _ -> false
let elt = function RTptr t | RTarray (t, _) -> t | _ -> failwith "elt"

let rank = function
  | RTi8 | RTu8 | RTi16 | RTu16 | RTi32 -> 0
  | RTu32 -> 1
  | RTi64 -> 2
  | RTu64 -> 3
  | RTf32 -> 4
  | RTf64 -> 5
  | _ -> failwith "rank"

let of_rank = function
  | 0 -> RTi32 | 1 -> RTu32 | 2 -> RTi64 | 3 -> RTu64 | 4 -> RTf32 | _ -> RTf64

let arith a b = of_rank (max (rank (rty a)) (rank (rty b)))
let ci n = REint (z n, RTi32)
let cu n = REint (z n, RTu32)
let cl n = REint (z n, RTi64)
let cd (f : float) = REfloat (BigZ.of_int64 (Stdlib.Int64.bits_of_float f), RTf64)
let tmp ty id = REtemp (z id, ty)
let t id = tmp RTi32 id
let var ty id = REvar (z id, ty)
let cast ty e = if rty e = ty then e else REcast (e, ty)

let add a b =
  if is_ptr (rty a) then REbinop (MBadd, a, b, RTptr (elt (rty a)))
  else REbinop (MBadd, a, b, arith a b)

let sub a b =
  if is_ptr (rty a) && is_ptr (rty b) then REbinop (MBsub, a, b, RTi64)
  else if is_ptr (rty a) then REbinop (MBsub, a, b, RTptr (elt (rty a)))
  else REbinop (MBsub, a, b, arith a b)

let ar op a b = REbinop (op, a, b, arith a b)
let mul = ar MBmul
let div = ar MBdiv
let md = ar MBmod
let band = ar MBand
let shl a b = REbinop (MBshl, a, b, of_rank (rank (rty a)))
let shr a b = REbinop (MBshr, a, b, of_rank (rank (rty a)))
let cmp op a b = REbinop (op, a, b, RTi32)
let lt = cmp MBlt
let le = cmp MBle
let gt = cmp MBgt
let ge = cmp MBge
let eq = cmp MBeq
let ne = cmp MBne
let neg a = REunop (MUneg, a, of_rank (rank (rty a)))
let idx a i = REindex (a, i, elt (rty a))
let fld a f ty = REfield (a, z f, ty)
let addr e = REaddrof (e, RTptr (rty e))
let deref p = REderef (p, elt (rty p))

let set x e =
  match x with REtemp (id, ty) -> RSset (id, cast ty e) | _ -> failwith "set"

let asg l e = RSassign (l, e)
let ret e = RSreturn (Some e)
let call x f args =
  match x with REtemp (id, _) -> RScall (Some id, z f, args) | _ -> failwith "call"

let rec seq = function [] -> RSskip | [ s ] -> s | s :: r -> RSseq (s, seq r)
let rec cases = function [] -> RCnil | (l, s) :: r -> RCcons (Option.map z l, s, cases r)

(* Collection of the temporaries and variables of a body. *)
let rec ex_fold f acc e =
  let acc = f acc e in
  match e with
  | REint _ | REfloat _ | REtemp _ | REvar _ -> acc
  | REderef (a, _) | REaddrof (a, _) | REfield (a, _, _) | REunop (_, a, _) | REcast (a, _) ->
      ex_fold f acc a
  | REbinop (_, a, b, _) | REindex (a, b, _) -> ex_fold f (ex_fold f acc a) b

let rec st_fold f acc s =
  let e = ex_fold f in
  match s with
  | RSskip | RSbreak | RScontinue | RSreturn None -> acc
  | RSassign (a, b) -> e (e acc a) b
  | RSset (_, a) | RSreturn (Some a) -> e acc a
  | RScall (_, _, args) -> List.fold_left e acc args
  | RSseq (a, b) | RSloop (a, b) -> st_fold f (st_fold f acc a) b
  | RSif (c, a, b) -> st_fold f (st_fold f (e acc c) a) b
  | RSwhile (c, a) | RSdowhile (c, a) -> st_fold f (e acc c) a
  | RSfor (i, c, b, n) -> st_fold f (st_fold f (e (st_fold f acc i) c) b) n
  | RSswitch (c, cs) -> cs_fold f (e acc c) cs

and cs_fold f acc = function
  | RCnil -> acc
  | RCcons (_, s, r) -> cs_fold f (st_fold f acc s) r

let add_once x l = if List.mem x l then l else l @ [ x ]

(* Temporaries assigned by [Sset] / calls carry their type in the reads;
   a temporary that is only written is given the type [int]. *)
let rec st_writes acc = function
  | RSset (id, _) | RScall (Some id, _, _) -> add_once id acc
  | RSseq (a, b) | RSloop (a, b) | RSif (_, a, b) -> st_writes (st_writes acc a) b
  | RSwhile (_, a) | RSdowhile (_, a) -> st_writes acc a
  | RSfor (i, _, b, n) -> st_writes (st_writes (st_writes acc i) b) n
  | RSswitch (_, cs) ->
      let rec go acc = function RCnil -> acc | RCcons (_, s, r) -> go (st_writes acc s) r in
      go acc cs
  | _ -> acc

let fn id rt params body : R.rich_fun =
  let params = List.map (fun (i, ty) -> (z i, ty)) params in
  let temps =
    st_fold (fun acc e -> match e with REtemp (i, ty) -> add_once (i, ty) acc | _ -> acc) [] body in
  let temps =
    List.fold_left
      (fun acc i -> if List.mem_assoc i acc then acc else acc @ [ (i, RTi32) ])
      temps (st_writes [] body) in
  let temps = List.filter (fun (i, _) -> not (List.mem_assoc i params)) temps in
  let vars =
    st_fold (fun acc e -> match e with REvar (i, ty) -> add_once (i, ty) acc | _ -> acc) [] body in
  { R.rf_id = z id; rf_ret = rt; rf_params = params; rf_vars = vars; rf_temps = temps;
    rf_body = body }

type case = {
  name : string;
  comps : R.rich_comp list;
  funs : R.rich_fun list;  (* entry point: function 50, returns int *)
  args : (int * int) list;
  safe : int list -> bool;  (* inputs on which the C execution is defined *)
  expect : (int * int) option;  (* exact interval expected from RichEngine_core *)
}

let case ?(comps = []) ?(args = []) ?(safe = fun _ -> true) ?expect name funs =
  { name; comps; funs; args; safe; expect }

let comp ?(union = false) id members : R.rich_comp =
  { R.cd_id = z id; cd_union = union; cd_members = List.map (fun (f, ty) -> (z f, ty)) members }

let prog_of (c : case) : R.rich_prog = { R.rp_comps = c.comps; rp_funs = c.funs; rp_main = z 50 }

let rec inputs = function
  | [] -> [ [] ]
  | (lo, hi) :: r ->
      let rest = inputs r in
      List.concat_map (fun v -> List.map (fun l -> v :: l) rest) (List.init (hi - lo + 1) (fun k -> lo + k))

let safe_inputs (c : case) = List.filter c.safe (inputs c.args)

(* ------------------------------------------------------------------ *)
(* The oracle corpus                                                   *)
(* ------------------------------------------------------------------ *)

let i32 = RTi32
let pi = RTptr RTi32
let arr n = RTarray (RTi32, z n)
let main ?(params = []) body = fn 50 RTi32 (List.map (fun i -> (i, RTi32)) params) body
let for_ x n body = RSfor (set x (ci 0), lt x (ci n), body, set x (add x (ci 1)))

let oracle : case list =
  let s100 = RTstruct (z 100) in
  let sv = var s100 10 in
  let c_s100 = comp 100 [ (1, RTi32); (2, RTf64); (3, pi) ] in
  let a10 = var (arr 10) 10 in
  let a4 = var (arr 4) 10 in
  let x = var i32 11 and y = var i32 12 in
  let p = tmp pi 5 and q = tmp pi 6 in
  let pp = var pi 13 in
  let dv = var RTf64 14 in
  let u8v = var RTu8 15 and i8v = var RTi8 16 and i16v = var RTi16 17 in
  let lv = var RTi64 18 and uv = var RTu32 19 in
  let un = RTunion (z 101) in
  let c_un = comp ~union:true 101 [ (1, RTi32); (2, RTu32) ] in
  let unv = var un 20 in
  let s102 = RTstruct (z 102) in
  let c_s102 = comp 102 [ (1, RTi32); (2, RTi32) ] in
  let s103 = RTstruct (z 103) in
  let c_s103 = comp 103 [ (1, s102); (2, RTptr s102) ] in
  let nv = var s103 21 in
  let sw4 body_of =
    RSswitch
      ( t 1,
        cases
          [ (Some 0, seq [ body_of 10; RSbreak ]); (Some 1, body_of 20);
            (Some 2, seq [ body_of 30; RSbreak ]); (None, body_of 40) ] ) in
  [
    (* --- values, memory cells of every chunk ------------------------- *)
    case "const" ~expect:(7, 7) [ main (ret (ci 7)) ];
    case "local_int" ~expect:(12, 12) [ main (seq [ asg x (ci 5); asg y (add x (ci 7)); ret y ]) ];
    case "local_u8_wrap" ~expect:(44, 44)
      [ main (seq [ asg u8v (cast RTu8 (ci 300)); ret (cast i32 u8v) ]) ];
    case "local_i8_sign" ~expect:(-56, -56)
      [ main (seq [ asg i8v (cast RTi8 (ci 200)); ret (cast i32 i8v) ]) ];
    case "local_i16" ~expect:(-2, -2) [ main (seq [ asg i16v (cast RTi16 (ci 65534)); ret (cast i32 i16v) ]) ];
    case "local_i64" ~expect:(5, 5)
      [ main (seq [ asg lv (mul (cl 4000000000) (cl 5)); ret (cast i32 (div lv (cl 4000000000))) ]) ];
    case "local_u32" ~expect:(1, 1)
      [ main (seq [ asg uv (cu 4294967295); ret (cast i32 (gt uv (cu 7))) ]) ];
    case "double_cell" ~expect:(7, 7)
      [ main (seq [ asg dv (cd 2.5); asg dv (ar MBmul dv (cd 3.0)); ret (cast i32 dv) ]) ];
    case "double_arg" ~args:[ (0, 4) ] ~expect:(1, 3)
      [ main ~params:[ 1 ]
          (seq [ asg dv (ar MBadd (cast RTf64 (t 1)) (cd 2.75)); ret (cast i32 (ar MBdiv dv (cd 2.0))) ]) ];
    case "union_sign" ~comps:[ c_un ] ~expect:(1, 1)
      [ main (seq [ asg (fld unv 1 i32) (ci (-1)); ret (cast i32 (gt (fld unv 2 RTu32) (cu 100))) ]) ];
    (* --- pointers in memory ------------------------------------------- *)
    case "ptr_local" ~expect:(9, 9)
      [ main (seq [ asg x (ci 3); set p (addr x); asg (deref p) (ci 9); ret x ]) ];
    case "ptr_in_cell" ~expect:(11, 11)
      [ main (seq [ asg x (ci 1); asg pp (addr x); asg (deref pp) (ci 11); ret x ]) ];
    case "ptr_in_struct" ~comps:[ c_s100 ] ~expect:(5, 5)
      [ main
          (seq
             [ asg (fld sv 1 i32) (ci 3); asg (fld sv 3 pi) (addr (fld sv 1 i32));
               asg (deref (fld sv 3 pi)) (ci 5); ret (fld sv 1 i32) ]) ];
    case "struct_double_field" ~comps:[ c_s100 ] ~expect:(8, 8)
      [ main
          (seq
             [ asg (fld sv 1 i32) (ci 4); asg (fld sv 2 RTf64) (cd 4.5);
               ret (cast i32 (ar MBadd (fld sv 2 RTf64) (cast RTf64 (fld sv 1 i32)))) ]) ];
    case "nested_struct" ~comps:[ c_s102; c_s103 ] ~expect:(30, 30)
      [ main
          (seq
             [ asg (fld (fld nv 1 s102) 1 i32) (ci 10); asg (fld (fld nv 1 s102) 2 i32) (ci 20);
               asg (fld nv 2 (RTptr s102)) (addr (fld nv 1 s102));
               ret (add (fld (deref (fld nv 2 (RTptr s102))) 1 i32)
                      (fld (deref (fld nv 2 (RTptr s102))) 2 i32)) ]) ];
    case "struct_copy" ~comps:[ c_s102 ] ~expect:(7, 7)
      [ main
          (seq
             [ asg (fld (var s102 22) 1 i32) (ci 3); asg (fld (var s102 22) 2 i32) (ci 4);
               asg (var s102 23) (var s102 22);
               ret (add (fld (var s102 23) 1 i32) (fld (var s102 23) 2 i32)) ]) ];
    case "ptr_select" ~args:[ (0, 1) ] ~expect:(3, 4)
      [ main ~params:[ 1 ]
          (seq
             [ asg x (ci 3); asg y (ci 4);
               RSif (t 1, set p (addr x), set p (addr y)); ret (deref p) ]) ];
    case "ptr_weak_update" ~args:[ (0, 1) ] ~expect:(3, 9)
      [ main ~params:[ 1 ]
          (seq
             [ asg x (ci 3); asg y (ci 4);
               RSif (t 1, set p (addr x), set p (addr y)); asg (deref p) (ci 9); ret x ]) ];
    case "array_const_index" ~expect:(6, 6)
      [ main (seq [ asg (idx a4 (ci 0)) (ci 2); asg (idx a4 (ci 3)) (ci 4);
                    ret (add (idx a4 (ci 0)) (idx a4 (ci 3))) ]) ];
    case "array_loop_fill"
      [ main
          (seq [ for_ (t 2) 4 (asg (idx a4 (t 2)) (mul (t 2) (ci 2))); ret (idx a4 (ci 3)) ]) ];
    case "array_ptr_walk"
      [ main
          (seq
             [ for_ (t 2) 4 (asg (idx a4 (t 2)) (ci 1)); set (t 3) (ci 0);
               RSfor (set p a4, lt p (add a4 (ci 4)), set (t 3) (add (t 3) (deref p)), set p (add p (ci 1)));
               ret (t 3) ]) ];
    (* --- pointer subtraction and comparisons -------------------------- *)
    case "psub_same_array" ~expect:(5, 5)
      [ main (seq [ set p (add a10 (ci 7)); set q (add a10 (ci 2)); ret (cast i32 (sub p q)) ]) ];
    case "psub_range" ~args:[ (0, 3) ] ~expect:(2, 5)
      [ main ~params:[ 1 ]
          (seq [ set p (add a10 (add (t 1) (ci 4))); set q (add a10 (ci 2)); ret (cast i32 (sub p q)) ]) ];
    case "pcmp_lt_same_array" ~expect:(1, 1)
      [ main (seq [ set p (add a10 (ci 2)); set q (add a10 (ci 7)); ret (lt p q) ]) ];
    case "pcmp_eq_distinct" ~expect:(0, 0)
      [ main (seq [ asg x (ci 1); asg y (ci 1); set p (addr x); set q (addr y); ret (eq p q) ]) ];
    case "pcmp_ne_same" ~expect:(0, 0)
      [ main (seq [ asg x (ci 1); set p (addr x); set q (addr x); ret (ne p q) ]) ];
    case "pcmp_null"
      [ main (seq [ asg x (ci 1); set p (addr x); ret (ne p (REcast (ci 0, pi))) ]) ];
    case "pcmp_guard" ~args:[ (0, 6) ]
      [ main ~params:[ 1 ]
          (seq
             [ set p (add a10 (t 1)); set q (add a10 (ci 3)); set (t 2) (ci 0);
               RSif (lt p q, set (t 2) (cast i32 (sub q p)), RSskip); ret (t 2) ]) ];
    (* --- control flow -------------------------------------------------- *)
    case "if_join" ~args:[ (0, 9) ] ~expect:(1, 2)
      [ main ~params:[ 1 ] (seq [ RSif (lt (t 1) (ci 5), set (t 2) (ci 1), set (t 2) (ci 2)); ret (t 2) ]) ];
    case "while_count" ~expect:(10, 10)
      [ main (seq [ set (t 2) (ci 0); RSwhile (lt (t 2) (ci 10), set (t 2) (add (t 2) (ci 1))); ret (t 2) ]) ];
    case "loop_narrow_bound" ~expect:(50, 50)
      [ main (seq [ set (t 2) (ci 0); RSwhile (lt (t 2) (ci 50), set (t 2) (add (t 2) (ci 1))); ret (t 2) ]) ];
    case "dowhile" ~expect:(5, 5)
      [ main (seq [ set (t 2) (ci 0); RSdowhile (lt (t 2) (ci 5), set (t 2) (add (t 2) (ci 1))); ret (t 2) ]) ];
    case "for_sum"
      [ main (seq [ set (t 3) (ci 0); for_ (t 2) 5 (set (t 3) (add (t 3) (t 2))); ret (t 3) ]) ];
    case "loop_break" ~expect:(3, 3)
      [ main
          (seq
             [ set (t 2) (ci 0);
               RSwhile (ci 1, seq [ RSif (ge (t 2) (ci 3), RSbreak, RSskip); set (t 2) (add (t 2) (ci 1)) ]);
               ret (t 2) ]) ];
    case "loop_continue"
      [ main
          (seq
             [ set (t 3) (ci 0);
               for_ (t 2) 6 (seq [ RSif (eq (md (t 2) (ci 2)) (ci 0), RScontinue, RSskip);
                                   set (t 3) (add (t 3) (ci 1)) ]);
               ret (t 3) ]) ];
    case "loop_long" ~args:[ (0, 3) ]
      [ main ~params:[ 1 ]
          (seq [ set (t 3) (t 1); for_ (t 2) 100 (set (t 3) (add (t 3) (ci 1))); ret (t 3) ]) ];
    case "nested_loops"
      [ main
          (seq
             [ set (t 4) (ci 0);
               for_ (t 2) 3 (for_ (t 3) 3 (set (t 4) (add (t 4) (ci 1)))); ret (t 4) ]) ];
    case "switch_all" ~args:[ (0, 3) ] ~expect:(10, 40)
      [ main ~params:[ 1 ] (seq [ sw4 (fun n -> set (t 2) (ci n)); ret (t 2) ]) ];
    case "switch_low" ~args:[ (0, 1) ] ~expect:(10, 30)
      [ main ~params:[ 1 ] (seq [ sw4 (fun n -> set (t 2) (ci n)); ret (t 2) ]) ];
    case "switch_default_only" ~args:[ (5, 9) ] ~expect:(40, 40)
      [ main ~params:[ 1 ] (seq [ sw4 (fun n -> set (t 2) (ci n)); ret (t 2) ]) ];
    case "switch_no_default" ~args:[ (0, 5) ] ~expect:(1, 7)
      [ main ~params:[ 1 ]
          (seq
             [ set (t 2) (ci 7);
               RSswitch (t 1, cases [ (Some 1, seq [ set (t 2) (ci 1); RSbreak ]);
                                      (Some 3, seq [ set (t 2) (ci 3); RSbreak ]) ]);
               ret (t 2) ]) ];
    case "switch_in_loop"
      [ main
          (seq
             [ set (t 3) (ci 0);
               for_ (t 2) 4
                 (RSswitch (t 2, cases [ (Some 0, seq [ set (t 3) (add (t 3) (ci 1)); RSbreak ]);
                                         (Some 2, RScontinue);
                                         (None, set (t 3) (add (t 3) (ci 10))) ]));
               ret (t 3) ]) ];
    case "switch_return" ~args:[ (0, 2) ] ~expect:(5, 7)
      [ main ~params:[ 1 ]
          (seq [ RSswitch (t 1, cases [ (Some 0, ret (ci 5)); (Some 1, ret (ci 6)) ]); ret (ci 7) ]) ];
    (* --- calls ----------------------------------------------------------- *)
    case "call_add" ~expect:(5, 5)
      [ main (seq [ call (t 3) 51 [ ci 2; ci 3 ]; ret (t 3) ]);
        fn 51 i32 [ (1, i32); (2, i32) ] (ret (add (t 1) (t 2))) ];
    case "call_range" ~args:[ (0, 4) ] ~expect:(1, 9)
      [ main ~params:[ 1 ] (seq [ call (t 3) 51 [ t 1; ci 1 ]; ret (t 3) ]);
        fn 51 i32 [ (1, i32); (2, i32) ] (ret (add (mul (t 1) (ci 2)) (t 2))) ];
    case "call_out_param" ~expect:(42, 42)
      [ main (seq [ asg x (ci 0); RScall (None, z 51, [ addr x; ci 42 ]); ret x ]);
        fn 51 RTvoid [ (1, pi); (2, i32) ] (seq [ asg (deref (tmp pi 1)) (t 2); RSreturn None ]) ];
    case "call_nested" ~args:[ (0, 3) ] ~expect:(2, 8)
      [ main ~params:[ 1 ] (seq [ call (t 3) 51 [ t 1 ]; ret (t 3) ]);
        fn 51 i32 [ (1, i32) ] (seq [ call (t 2) 52 [ t 1 ]; ret (mul (t 2) (ci 2)) ]);
        fn 52 i32 [ (1, i32) ] (ret (add (t 1) (ci 1))) ];
    case "call_twice" ~expect:(7, 7)
      [ main (seq [ call (t 3) 51 [ ci 2 ]; call (t 4) 51 [ t 3 ]; ret (add (t 3) (t 4)) ]);
        fn 51 i32 [ (1, i32) ] (ret (add (t 1) (ci 1))) ];
    case "call_callee_locals" ~expect:(5, 5)
      [ main (seq [ call (t 3) 51 [ ci 2 ]; call (t 4) 51 [ ci 1 ]; ret (add (t 3) (t 4)) ]);
        fn 51 i32 [ (1, i32) ]
          (seq [ asg x (t 1); asg y (add x (ci 1)); ret (sub (add x y) (t 1)) ]) ];
    case "call_struct_ptr" ~comps:[ c_s102 ] ~expect:(7, 7)
      [ main
          (seq
             [ asg (fld (var s102 22) 1 i32) (ci 3); asg (fld (var s102 22) 2 i32) (ci 4);
               call (t 3) 51 [ addr (var s102 22) ]; ret (t 3) ]);
        fn 51 i32 [ (1, RTptr s102) ]
          (ret (add (fld (deref (tmp (RTptr s102) 1)) 1 i32) (fld (deref (tmp (RTptr s102) 1)) 2 i32))) ];
    case "call_in_loop"
      [ main
          (seq [ set (t 3) (ci 0); for_ (t 2) 4 (call (t 3) 51 [ t 3 ]); ret (t 3) ]);
        fn 51 i32 [ (1, i32) ] (ret (add (t 1) (ci 2))) ];
    case "recursion_fact" ~args:[ (0, 5) ] ~expect:(1, 120)
      [ main ~params:[ 1 ]
          (seq
             [ RSif (le (t 1) (ci 1), ret (ci 1), RSskip);
               call (t 2) 50 [ sub (t 1) (ci 1) ]; ret (mul (t 1) (t 2)) ]) ];
    case "recursion_deep" ~args:[ (0, 3) ]
      [ main ~params:[ 1 ] (seq [ call (t 3) 51 [ ci 20 ]; ret (add (t 3) (t 1)) ]);
        fn 51 i32 [ (1, i32) ]
          (seq
             [ RSif (le (t 1) (ci 0), ret (ci 0), RSskip);
               call (t 2) 51 [ sub (t 1) (ci 1) ]; ret (add (t 2) (ci 1)) ]) ];
    (* --- relations (octagon component) --------------------------------- *)
    case "oct_guard_lt" ~args:[ (0, 10); (0, 10) ]
      [ main ~params:[ 1; 2 ]
          (seq [ RSif (lt (t 1) (t 2), RSif (le (t 2) (ci 5), ret (t 1), RSskip), RSskip); ret (ci 0) ]) ];
    case "oct_copy_shift" ~args:[ (0, 10) ]
      [ main ~params:[ 1 ]
          (seq [ set (t 2) (add (t 1) (ci 3)); RSif (le (t 2) (ci 6), ret (t 1), RSskip); ret (ci 0) ]) ];
    case "oct_two_counters"
      [ main
          (seq
             [ set (t 2) (ci 0); set (t 3) (ci 0);
               RSwhile (lt (t 2) (ci 50), seq [ set (t 2) (add (t 2) (ci 1)); set (t 3) (add (t 3) (ci 1)) ]);
               ret (t 3) ]) ];
    case "oct_diff" ~args:[ (0, 10); (0, 10) ] ~expect:(0, 10)
      [ main ~params:[ 1; 2 ]
          (seq [ set (t 3) (ci 0); RSif (lt (t 1) (t 2), set (t 3) (sub (t 2) (t 1)), RSskip); ret (t 3) ]) ];
    case "oct_sub_const" ~args:[ (0, 10) ] ~expect:(3, 3)
      [ main ~params:[ 1 ]
          (seq
             [ RSif (le (t 1) (ci 10), seq [ set (t 2) (add (t 1) (ci 3)); ret (sub (t 2) (t 1)) ], RSskip);
               ret (ci 3) ]) ];
    case "oct_loop_add_zero" ~args:[ (0, 10); (0, 10) ] ~expect:(0, 4)
      [ main ~params:[ 1; 2 ]
          (seq
             [ set (t 3) (ci 0);
               RSif
                 ( lt (t 1) (t 2),
                   seq
                     [ RSwhile
                         ( lt (t 3) (ci 3),
                           seq [ set (t 1) (add (t 1) (ci 0)); set (t 3) (add (t 3) (ci 1)) ] );
                       RSif (le (t 2) (ci 5), ret (t 1), RSskip) ],
                   RSskip );
               ret (ci 0) ]) ];
    (* --- arithmetic, alarms on excluded inputs --------------------------- *)
    case "div_safe" ~args:[ (1, 4) ] ~expect:(3, 12)
      [ main ~params:[ 1 ] (ret (div (ci 12) (t 1))) ];
    case "div_maybe_zero" ~args:[ (0, 3) ] ~safe:(fun l -> List.hd l <> 0)
      [ main ~params:[ 1 ] (ret (div (ci 12) (t 1))) ];
    case "mod_shift" ~args:[ (0, 7) ]
      [ main ~params:[ 1 ] (ret (add (md (t 1) (ci 3)) (shr (shl (t 1) (ci 4)) (ci 2)))) ];
    case "bitand" ~args:[ (0, 15) ] [ main ~params:[ 1 ] (ret (band (t 1) (ci 6))) ];
    case "neg_cast" ~args:[ (0, 5) ] ~expect:(-5, 0)
      [ main ~params:[ 1 ] (ret (neg (t 1))) ];
    case "index_maybe_oob" ~args:[ (0, 5) ] ~safe:(fun l -> List.hd l < 4)
      [ main ~params:[ 1 ]
          (seq [ for_ (t 2) 4 (asg (idx a4 (t 2)) (ci 1)); ret (idx a4 (t 1)) ]) ];
    case "uninit_maybe" ~args:[ (0, 4) ] ~safe:(fun l -> List.hd l >= 3)
      [ main ~params:[ 1 ]
          (seq
             [ RSfor (set (t 2) (ci 0), lt (t 2) (t 1), asg (idx a4 (t 2)) (ci 1), set (t 2) (add (t 2) (ci 1)));
               ret (idx a4 (ci 2)) ]) ];
    case "overflow_maybe" ~args:[ (0, 3) ] ~safe:(fun l -> List.hd l < 3)
      [ main ~params:[ 1 ] (ret (add (ci 2147483645) (t 1))) ];
  ]

(* ------------------------------------------------------------------ *)
(* Concrete interpreter (subset used by the generated snippets)         *)
(* ------------------------------------------------------------------ *)

exception UB
exception Unsupported
exception Brk
exception Cont
exception Ret of int

let chk v = if v > 0x3fffffff || v < -0x3fffffff then raise UB else v

let interp (c : case) (input : int list) : int =
  let fuel = ref 100000 in
  let rec run_fun id (args : int list) : int =
    let f = List.find (fun (f : R.rich_fun) -> zi f.R.rf_id = id) c.funs in
    let temps : (int, int) Hashtbl.t = Hashtbl.create 8 in
    let arrays : (int, int option array) Hashtbl.t = Hashtbl.create 2 in
    List.iter2 (fun (i, _) v -> Hashtbl.replace temps (zi i) v) f.R.rf_params args;
    List.iter
      (fun (i, ty) ->
        match ty with
        | RTarray (RTi32, n) -> Hashtbl.replace arrays (zi i) (Array.make (zi n) None)
        | _ -> raise Unsupported)
      f.R.rf_vars;
    let rec ev = function
      | REint (n, RTi32) -> zi n
      | REtemp (i, RTi32) -> ( try Hashtbl.find temps (zi i) with Not_found -> raise UB)
      | REindex (REvar (a, _), i, RTi32) ->
          let arr = Hashtbl.find arrays (zi a) in
          let k = ev i in
          if k < 0 || k >= Array.length arr then raise UB;
          ( match arr.(k) with Some v -> v | None -> raise UB)
      | REcast (a, RTi32) when rty a = RTi32 -> ev a
      | REunop (MUneg, a, RTi32) -> chk (-ev a)
      | REbinop (op, a, b, RTi32) -> (
          let x = ev a in
          let y = ev b in
          let bo v = if v then 1 else 0 in
          match op with
          | MBadd -> chk (x + y)
          | MBsub -> chk (x - y)
          | MBmul -> chk (x * y)
          | MBdiv -> if y = 0 then raise UB else x / y
          | MBmod -> if y = 0 then raise UB else x mod y
          | MBlt -> bo (x < y)
          | MBle -> bo (x <= y)
          | MBgt -> bo (x > y)
          | MBge -> bo (x >= y)
          | MBeq -> bo (x = y)
          | MBne -> bo (x <> y)
          | _ -> raise Unsupported)
      | _ -> raise Unsupported
    in
    let rec ex s =
      decr fuel;
      if !fuel <= 0 then raise UB;
      match s with
      | RSskip -> ()
      | RSset (i, e) -> Hashtbl.replace temps (zi i) (ev e)
      | RSassign (REindex (REvar (a, _), i, RTi32), e) ->
          let arr = Hashtbl.find arrays (zi a) in
          let k = ev i in
          if k < 0 || k >= Array.length arr then raise UB;
          arr.(k) <- Some (ev e)
      | RSassign _ -> raise Unsupported
      | RScall (Some i, f, args) -> Hashtbl.replace temps (zi i) (run_fun (zi f) (List.map ev args))
      | RScall (None, _, _) -> raise Unsupported
      | RSseq (a, b) -> ex a; ex b
      | RSif (cnd, a, b) -> if ev cnd <> 0 then ex a else ex b
      | RSwhile (cnd, b) -> (
          try
            while ev cnd <> 0 do
              decr fuel;
              if !fuel <= 0 then raise UB;
              try ex b with Cont -> ()
            done
          with Brk -> ())
      | RSfor (i, cnd, b, n) -> (
          ex i;
          try
            while ev cnd <> 0 do
              decr fuel;
              if !fuel <= 0 then raise UB;
              (try ex b with Cont -> ());
              ex n
            done
          with Brk -> ())
      | RSdowhile _ | RSloop _ -> raise Unsupported
      | RSbreak -> raise Brk
      | RScontinue -> raise Cont
      | RSreturn (Some e) -> raise (Ret (ev e))
      | RSreturn None -> raise Unsupported
      | RSswitch (e, cs) -> (
          let v = ev e in
          let rec has = function
            | RCnil -> false
            | RCcons (Some l, _, r) -> zi l = v || has r
            | RCcons (None, _, r) -> has r in
          let exact = has cs in
          let rec go started = function
            | RCnil -> ()
            | RCcons (l, s, r) ->
                let started =
                  started
                  || match l with Some l -> exact && zi l = v | None -> not exact in
                if started then ex s;
                go started r in
          try go false cs with Brk -> ())
    in
    try ex f.R.rf_body; raise UB with Ret v -> v
  in
  run_fun 50 input

(* ------------------------------------------------------------------ *)
(* Seeded snippets                                                     *)
(* ------------------------------------------------------------------ *)

let rng = ref 42
let rnd n =
  rng := ((!rng * 1103515245) + 12345) land 0x3fffffff;
  (!rng lsr 8) mod n
let pick l = List.nth l (rnd (List.length l))

let gen_snippet (k : int) : case =
  let nargs = 1 + rnd 2 in
  let args = List.init nargs (fun _ -> let lo = rnd 4 - 1 in (lo, lo + 1 + rnd 4)) in
  let use_arr = rnd 2 = 0 in
  let use_call = rnd 3 = 0 in
  let a4 = var (arr 4) 10 in
  let leaves () =
    List.init nargs (fun i -> t (i + 1)) @ [ t 3; t 4; t 5 ]
    @ (if use_arr then [ idx a4 (ci (rnd 4)) ] else []) in
  let leaf () = if rnd 3 = 0 then ci (rnd 9 - 3) else pick (leaves ()) in
  let rec expr d =
    if d = 0 then leaf ()
    else
      match rnd 6 with
      | 0 | 1 -> add (expr (d - 1)) (expr (d - 1))
      | 2 -> sub (expr (d - 1)) (expr (d - 1))
      | 3 -> mul (expr (d - 1)) (ci (rnd 4))
      | _ -> leaf () in
  let cond () = cmp (pick [ MBlt; MBle; MBgt; MBge; MBeq; MBne ]) (expr 1) (expr 1) in
  let wtmp () = t (3 + rnd 3) in
  let simple () =
    if use_arr && rnd 4 = 0 then asg (idx a4 (ci (rnd 4))) (expr 1) else set (wtmp ()) (expr 2) in
  let rec stmt d =
    match rnd (if d = 0 then 2 else 9) with
    | 0 | 1 -> simple ()
    | 2 | 3 -> RSif (cond (), stmt (d - 1), if rnd 2 = 0 then RSskip else stmt (d - 1))
    | 4 ->
        let x = wtmp () in
        RSfor (set (t 6) (ci 0), lt (t 6) (ci (1 + rnd 5)),
               seq [ set x (add x (ci (rnd 4 - 1))); (if rnd 2 = 0 then simple () else RSskip) ],
               set (t 6) (add (t 6) (ci 1)))
    | 5 ->
        let x = wtmp () in
        RSswitch
          ( pick (leaves ()),
            cases
              ([ (Some 0, seq [ set x (expr 1); RSbreak ]); (Some 1, set x (expr 1));
                 (Some 2, seq [ simple (); RSbreak ]) ]
              @ if rnd 2 = 0 then [ (None, simple ()) ] else []) )
    | 6 when use_call -> call (wtmp ()) 51 [ expr 1; expr 1 ]
    | 7 ->
        let a = pick (leaves ()) and b = pick (leaves ()) in
        RSif (lt a b, set (wtmp ()) (sub b a), RSskip)
    | _ -> simple () in
  let init =
    [ set (t 3) (expr 1) ]
    @ (if use_arr then List.init 4 (fun i -> asg (idx a4 (ci i)) (ci (rnd 7 - 2))) else []) in
  (* [t 3] is read by [expr] before the others exist: build in order. *)
  let pre = [ set (t 3) (ci (rnd 5)); set (t 4) (ci (rnd 5 - 2)); set (t 5) (ci (rnd 3)) ] in
  let body = seq (pre @ init @ List.init (2 + rnd 3) (fun _ -> stmt 2) @ [ ret (expr 2) ]) in
  let helper =
    fn 51 RTi32 [ (1, RTi32); (2, RTi32) ]
      (seq
         [ RSif (lt (t 1) (t 2), ret (add (sub (t 2) (t 1)) (ci (rnd 3))), RSskip);
           ret (add (t 1) (ci (rnd 4 - 1))) ]) in
  let m = fn 50 RTi32 (List.init nargs (fun i -> (i + 1, RTi32))) body in
  case (Printf.sprintf "snip_%03d" k) ~args (if use_call then [ m; helper ] else [ m ])

let snippet_ok (c : case) =
  try
    List.iter (fun inp -> ignore (interp c inp)) (inputs c.args);
    true
  with UB | Unsupported -> false

let snippets () : case list =
  rng := (try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42) land 0x3fffffff;
  let n = try int_of_string (Sys.getenv "DIFF_RANDOM_CASES") with Not_found -> 120 in
  let rec one k tries =
    let c = gen_snippet k in
    if snippet_ok c then c else if tries > 2000 then failwith "snippet generation" else one k (tries + 1) in
  List.init n (fun k -> one (k + 1) 0)

(* ------------------------------------------------------------------ *)
(* C99 printer                                                         *)
(* ------------------------------------------------------------------ *)

let rec ctype pre = function
  | RTvoid -> "void"
  | RTi8 -> "signed char"
  | RTu8 -> "unsigned char"
  | RTi16 -> "short"
  | RTu16 -> "unsigned short"
  | RTi32 -> "int"
  | RTu32 -> "unsigned int"
  | RTi64 -> "long long"
  | RTu64 -> "unsigned long long"
  | RTf32 -> "float"
  | RTf64 -> "double"
  | RTptr t -> ctype pre t ^ " *"
  | RTarray _ -> failwith "array type in expression position"
  | RTstruct id -> Printf.sprintf "struct %ss%d" pre (zi id)
  | RTunion id -> Printf.sprintf "union %ss%d" pre (zi id)

let cdecl pre ty name =
  match ty with
  | RTarray (e, n) -> Printf.sprintf "%s %s[%d]" (ctype pre e) name (zi n)
  | RTptr _ -> ctype pre ty ^ name
  | _ -> ctype pre ty ^ " " ^ name

let binop_c = function
  | MBadd -> "+" | MBsub -> "-" | MBmul -> "*" | MBdiv -> "/" | MBmod -> "%" | MBand -> "&"
  | MBor -> "|" | MBxor -> "^" | MBshl -> "<<" | MBshr -> ">>" | MBeq -> "==" | MBne -> "!="
  | MBlt -> "<" | MBgt -> ">" | MBle -> "<=" | MBge -> ">="

let rec cexpr pre e =
  let x = cexpr pre in
  match e with
  | REint (n, ty) ->
      let s = BigZ.to_string n in
      let lit =
        match ty with
        | RTu32 -> s ^ "U"
        | RTi64 -> s ^ "LL"
        | RTu64 -> s ^ "ULL"
        | RTi32 -> s
        | _ -> Printf.sprintf "(%s)%s" (ctype pre ty) s in
      if BigZ.sign n < 0 || ty <> RTi32 then "(" ^ lit ^ ")" else lit
  | REfloat (bits, RTf64) -> Printf.sprintf "%h" (Stdlib.Int64.float_of_bits (BigZ.to_int64 bits))
  | REfloat _ -> failwith "float constant"
  | REtemp (i, _) -> Printf.sprintf "t%d" (zi i)
  | REvar (i, _) -> Printf.sprintf "v%d" (zi i)
  | REderef (a, _) -> Printf.sprintf "(*%s)" (x a)
  | REaddrof (a, _) -> Printf.sprintf "(&%s)" (x a)
  | REfield (a, f, _) -> Printf.sprintf "%s.f%d" (x a) (zi f)
  | REunop (op, a, _) ->
      Printf.sprintf "(%s%s)" (match op with MUnotbool -> "!" | MUnotint -> "~" | MUneg -> "-" | MUabsfloat -> failwith "abs") (x a)
  | REbinop (op, a, b, _) -> Printf.sprintf "(%s %s %s)" (x a) (binop_c op) (x b)
  | REcast (a, ty) -> Printf.sprintf "((%s)%s)" (ctype pre ty) (x a)
  | REindex (a, i, _) -> Printf.sprintf "%s[%s]" (x a) (x i)

let rec ends_jump = function
  | RSbreak | RScontinue | RSreturn _ -> true
  | RSseq (_, b) -> ends_jump b
  | _ -> false

let rec cstmt pre ind b s =
  let p fmt = Printf.bprintf b ("%s" ^^ fmt ^^ "\n") ind in
  let x = cexpr pre in
  let sub = cstmt pre (ind ^ "  ") b in
  let simple = function
    | RSset (i, e) -> Printf.sprintf "t%d = %s" (zi i) (x e)
    | RSskip -> ""
    | _ -> failwith "for header" in
  match s with
  | RSskip -> ()
  | RSassign (l, e) -> p "%s = %s;" (x l) (x e)
  | RSset (i, e) -> p "t%d = %s;" (zi i) (x e)
  | RScall (r, f, args) ->
      p "%s%sf%d(%s);" (match r with Some i -> Printf.sprintf "t%d = " (zi i) | None -> "") pre (zi f)
        (String.concat ", " (List.map x args))
  | RSseq (a, c) -> cstmt pre ind b a; cstmt pre ind b c
  | RSif (c, a, RSskip) -> p "if (%s) {" (x c); sub a; p "}"
  | RSif (c, a, e) -> p "if (%s) {" (x c); sub a; p "} else {"; sub e; p "}"
  | RSloop _ -> failwith "Sloop is not printed"
  | RSwhile (c, a) -> p "while (%s) {" (x c); sub a; p "}"
  | RSdowhile (c, a) -> p "do {"; sub a; p "} while (%s);" (x c)
  | RSfor (i, c, a, n) -> p "for (%s; %s; %s) {" (simple i) (x c) (simple n); sub a; p "}"
  | RSbreak -> p "break;"
  | RScontinue -> p "continue;"
  | RSreturn None -> p "return;"
  | RSreturn (Some e) -> p "return %s;" (x e)
  | RSswitch (e, cs) ->
      p "switch (%s) {" (x e);
      let rec go prev = function
        | RCnil -> ()
        | RCcons (l, s, r) ->
            (match prev with Some ps when not (ends_jump ps) -> p "  /* fall through */" | _ -> ());
            (match l with Some l -> p "case %d:" (zi l) | None -> p "default:");
            cstmt pre (ind ^ "    ") b s;
            go (Some s) r in
      go None cs;
      p "}"

let cfun pre b (f : R.rich_fun) =
  let params =
    match f.R.rf_params with
    | [] -> "void"
    | l -> String.concat ", " (List.map (fun (i, ty) -> cdecl pre ty (Printf.sprintf "t%d" (zi i))) l) in
  Printf.bprintf b "static %s(%s)\n{\n" (cdecl pre f.R.rf_ret (Printf.sprintf "%sf%d" pre (zi f.R.rf_id))) params;
  List.iter (fun (i, ty) -> Printf.bprintf b "  %s;\n" (cdecl pre ty (Printf.sprintf "v%d" (zi i)))) f.R.rf_vars;
  List.iter (fun (i, ty) -> Printf.bprintf b "  %s;\n" (cdecl pre ty (Printf.sprintf "t%d" (zi i)))) f.R.rf_temps;
  cstmt pre "  " b f.R.rf_body;
  Printf.bprintf b "}\n\n"

let print_c (set : string) (title : string) (cs : case list) : string =
  let b = Buffer.create 65536 in
  Printf.bprintf b "/* %s\n   Generated by rich-engine-verified/diff/diff_probe.ml from the RichEngine_core\n" title;
  Printf.bprintf b "   ASTs of its corpus: do not edit.  Every program is delimited by PROG-BEGIN /\n";
  Printf.bprintf b "   PROG-END; its entry point is <prefix>f50.  Compiled as C99 it prints one line\n";
  Printf.bprintf b "   \"R <program> <input> <result>\" per input; under Frama-C (__FRAMAC__) the entry\n";
  Printf.bprintf b "   points eva_<set>_<program> call it on the whole argument ranges. */\n";
  Printf.bprintf b "#ifdef __FRAMAC__\n#include \"__fc_builtin.h\"\n#else\n#include <stdio.h>\n#endif\n\n";
  List.iteri
    (fun k (c : case) ->
      let id = k + 1 in
      let pre = Printf.sprintf "%c%d_" set.[0] id in
      Printf.bprintf b "/* PROG-BEGIN id=%d name=%s */\n" id c.name;
      List.iter
        (fun (cd : R.rich_comp) ->
          Printf.bprintf b "%s %ss%d {\n" (if cd.R.cd_union then "union" else "struct") pre (zi cd.R.cd_id);
          List.iter (fun (f, ty) -> Printf.bprintf b "  %s;\n" (cdecl pre ty (Printf.sprintf "f%d" (zi f)))) cd.R.cd_members;
          Printf.bprintf b "};\n\n")
        c.comps;
      (* Prototypes first: calls may be forward or recursive. *)
      List.iter
        (fun (f : R.rich_fun) ->
          let params =
            match f.R.rf_params with
            | [] -> "void"
            | l -> String.concat ", " (List.map (fun (i, ty) -> cdecl pre ty (Printf.sprintf "t%d" (zi i))) l) in
          Printf.bprintf b "static %s(%s);\n" (cdecl pre f.R.rf_ret (Printf.sprintf "%sf%d" pre (zi f.R.rf_id))) params)
        c.funs;
      Buffer.add_char b '\n';
      List.iter (cfun pre b) (List.rev c.funs);
      Printf.bprintf b "#ifdef __FRAMAC__\nvoid eva_%s_%d(void)\n{\n" set id;
      List.iteri (fun i (lo, hi) -> Printf.bprintf b "  int a%d = Frama_C_interval(%d, %d);\n" i lo hi) c.args;
      Printf.bprintf b "  int r = %sf50(%s);\n  Frama_C_show_each_res(r);\n}\n#endif\n" pre
        (String.concat ", " (List.mapi (fun i _ -> Printf.sprintf "a%d" i) c.args));
      Printf.bprintf b "/* PROG-END id=%d */\n\n" id)
    cs;
  Printf.bprintf b "#ifndef __FRAMAC__\nint main(void)\n{\n";
  List.iteri
    (fun k (c : case) ->
      let id = k + 1 in
      List.iteri
        (fun j inp ->
          Printf.bprintf b "  printf(\"R %d %d %%d\\n\", %c%d_f50(%s));\n" id j set.[0] id
            (String.concat ", " (List.map (fun v -> if v < 0 then Printf.sprintf "(%d)" v else string_of_int v) inp)))
        (safe_inputs c))
    cs;
  Printf.bprintf b "  return 0;\n}\n#endif\n";
  Buffer.contents b

(* ------------------------------------------------------------------ *)
(* Abstract results                                                    *)
(* ------------------------------------------------------------------ *)

(* [Bot]: no value; [Itv (lo, hi)] with optional bounds; [Top]: anything,
   possibly not an integer. *)
type res = Bot | Itv of int option * int option | Top

let res_str = function
  | Bot -> "bottom"
  | Top -> "top"
  | Itv (lo, hi) ->
      let s = function None -> "--" | Some v -> string_of_int v in
      Printf.sprintf "[%s..%s]" (s lo) (s hi)

let mem v = function
  | Bot -> false
  | Top -> true
  | Itv (lo, hi) ->
      (match lo with None -> true | Some l -> l <= v) && (match hi with None -> true | Some h -> v <= h)

(* Inclusion of concretizations restricted to the 32-bit integers. *)
let norm = function
  | Top -> Itv (None, None)
  | Itv (lo, hi) ->
      Itv ((match lo with Some l when l <= -2147483648 -> None | x -> x),
           (match hi with Some h when h >= 2147483647 -> None | x -> x))
  | Bot -> Bot

let incl a b =
  match (norm a, norm b) with
  | Bot, _ -> true
  | _, Bot -> false
  | Itv (l1, h1), Itv (l2, h2) ->
      (match (l1, l2) with _, None -> true | None, Some _ -> false | Some a, Some b -> b <= a)
      && (match (h1, h2) with _, None -> true | None, Some _ -> false | Some a, Some b -> a <= b)
  | _ -> true

type rel = Equal | FirstFiner | SecondFiner | Incomparable

let relate a b =
  match (incl a b, incl b a) with
  | true, true -> Equal
  | true, false -> FirstFiner
  | false, true -> SecondFiner
  | false, false -> Incomparable

let zo = Option.map zi

let rich_params () : R.rich_params =
  let g n d = z (try int_of_string (Sys.getenv n) with Not_found -> d) in
  { R.rq_hints = []; rq_iter = g "DIFF_RICH_ITER" 60; rq_delay = g "DIFF_RICH_DELAY" 12;
    rq_depth = g "DIFF_RICH_DEPTH" 8 }

(* Alarm kinds are compared by class: the index and memory-access kinds
   of Engine_core are one class (an array access is pointer arithmetic
   followed by a dereference in Clight). *)
let kind_class k = if k = 3 then 4 else k

let run_rich (c : case) : res * bool * int list * bool =
  let r = R.rich_analyze (rich_params ()) (prog_of c) (z 50) (List.map (fun (lo, hi) -> (z lo, z hi)) c.args) in
  let o = R.rich_ret_obs true r in
  let res =
    match o.R.ob_kind with
    | R.VKBottom -> Bot
    | R.VKInt -> Itv (zo o.R.ob_lo, zo o.R.ob_hi)
    | _ -> Top in
  let kinds = List.sort_uniq compare (List.map (fun k -> kind_class (zi k)) (R.rich_alarm_kinds r)) in
  (res, o.R.ob_init, kinds, R.rich_alarms_all_but r)

(* ------------------------------------------------------------------ *)
(* Engine_core on the programs its AST can express                      *)
(* ------------------------------------------------------------------ *)

exception No_engine of string

let rec e_type = function
  | RTi8 -> E.MI8 | RTu8 -> E.MU8 | RTi16 -> E.MI16 | RTu16 -> E.MU16 | RTi32 -> E.MI32
  | RTu32 -> E.MU32 | RTi64 -> E.MI64 | RTu64 -> E.MU64 | RTf32 -> E.MF32 | RTf64 -> E.MF64
  | RTptr t -> E.MPtr (e_type t)
  | RTarray (t, n) -> E.MArray (e_type t, n)
  | RTvoid -> raise (No_engine "void")
  | RTstruct _ | RTunion _ -> raise (No_engine "composite")

let e_unop = function
  | MUnotbool -> E.MUnotbool | MUnotint -> E.MUnotint | MUneg -> E.MUneg | MUabsfloat -> E.MUabsfloat

let e_binop = function
  | MBadd -> E.MBadd | MBsub -> E.MBsub | MBmul -> E.MBmul | MBdiv -> E.MBdiv | MBmod -> E.MBmod
  | MBand -> E.MBand | MBor -> E.MBor | MBxor -> E.MBxor | MBshl -> E.MBshl | MBshr -> E.MBshr
  | MBeq -> E.MBeq | MBne -> E.MBne | MBlt -> E.MBlt | MBgt -> E.MBgt | MBle -> E.MBle | MBge -> E.MBge

let rec e_expr = function
  | REint (n, ty) -> E.MEint (n, e_type ty)
  | REfloat (b, ty) -> E.MEfloat (b, e_type ty)
  | REtemp (i, ty) -> E.MEtemp (i, e_type ty)
  | REvar (i, ty) -> E.MEvar (i, e_type ty)
  | REderef (a, ty) -> E.MEderef (e_expr a, e_type ty)
  | REaddrof (a, ty) -> E.MEaddrof (e_expr a, e_type ty)
  | REfield _ -> raise (No_engine "composite")
  | REunop (op, a, ty) -> E.MEunop (e_unop op, e_expr a, e_type ty)
  | REbinop (op, a, b, ty) -> E.MEbinop (e_binop op, e_expr a, e_expr b, e_type ty)
  | REcast (a, ty) -> E.MEcast (e_expr a, e_type ty)
  | REindex (a, i, ty) -> E.MEindex (e_expr a, e_expr i, e_type ty)

let ret_tmp = z 999

let rec e_stmt = function
  | RSskip -> E.MSskip
  | RSassign (a, b) -> E.MSassign (e_expr a, e_expr b)
  | RSset (i, e) -> E.MSset (i, e_expr e)
  | RScall _ -> raise (No_engine "call")
  | RSseq (a, b) -> E.MSseq (e_stmt a, e_stmt b)
  | RSif (c, a, b) -> E.MSif (e_expr c, e_stmt a, e_stmt b)
  | RSloop (a, b) -> E.MSloop (e_stmt a, e_stmt b)
  | RSwhile (c, a) -> E.MSwhile (e_expr c, e_stmt a)
  | RSdowhile (c, a) -> E.MSdowhile (e_expr c, e_stmt a)
  | RSfor (i, c, b, n) -> E.MSfor (e_stmt i, e_expr c, e_stmt b, e_stmt n)
  | RSbreak -> E.MSbreak
  | RScontinue -> E.MScontinue
  | RSreturn None -> E.MSreturn None
  | RSreturn (Some e) -> E.MSseq (E.MSset (ret_tmp, e_expr (cast RTi32 e)), E.MSreturn None)
  | RSswitch _ -> raise (No_engine "switch")

let rec bits = function
  | RTi8 | RTu8 -> 8
  | RTi16 | RTu16 -> 16
  | RTi32 | RTu32 | RTf32 -> 32
  | RTi64 | RTu64 | RTf64 | RTptr _ -> 64
  | RTarray (t, n) -> bits t * zi n
  | _ -> raise (No_engine "composite")

let run_engine (c : case) : (res, string) result =
  try
    match c.funs with
    | [ f ] ->
        let body = e_stmt f.R.rf_body in
        let vars =
          List.mapi
            (fun k (i, ty) ->
              { E.av_id = i; av_base = z (k + 1); av_size = z (bits ty); av_global = false;
                av_read_only = false })
            f.R.rf_vars in
        let cfg = { E.ac_hints = []; ac_wfuel = z 40; ac_nfuel = z 2; ac_vars = vars } in
        let temps =
          List.map2
            (fun (i, _) (lo, hi) -> { E.tp_id = i; tp_signed = true; tp_lo = z lo; tp_hi = z hi })
            f.R.rf_params c.args in
        let o = E.api_analyze cfg body (E.api_init_state cfg temps []) in
        let ob = E.api_obs_temp (E.api_out_return o) ret_tmp in
        Ok
          (match ob.E.ob_kind with
          | E.VKBottom -> Bot
          | E.VKInt -> Itv (zo ob.E.ob_lo, zo ob.E.ob_hi)
          | _ -> Top)
    | _ -> Error "call"
  with No_engine why -> Error why

(* ------------------------------------------------------------------ *)
(* Reading the Eva logs and the concrete runs                           *)
(* ------------------------------------------------------------------ *)

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let lines s = String.split_on_char '\n' s

let find_sub s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = if i + m > n then None else if String.sub s i m = sub then Some i else go (i + 1) in
  go 0

let has s sub = find_sub s sub <> None

(* Value printed by Frama_C_show_each_res: "{5}", "{10; 30}", "[1..9]",
   "[1..9],1%2", "[--..--]". *)
let parse_value (v : string) : res =
  let v = String.trim v in
  let int_of s = try Some (int_of_string (String.trim s)) with _ -> None in
  let n = String.length v in
  if n >= 2 && v.[0] = '{' then
    match find_sub v "}" with
    | None -> Top
    | Some j -> (
        let items = String.split_on_char ';' (String.sub v 1 (j - 1)) in
        match List.map int_of items with
        | l when l <> [] && List.for_all (fun x -> x <> None) l ->
            let l = List.filter_map (fun x -> x) l in
            Itv (Some (List.fold_left min max_int l), Some (List.fold_left max min_int l))
        | _ -> Top)
  else if n >= 2 && v.[0] = '[' then
    match (find_sub v "..", find_sub v "]") with
    | Some i, Some j when i < j ->
        let b s = if String.trim s = "--" then Some None else Option.map (fun x -> Some x) (int_of s) in
        ( match (b (String.sub v 1 (i - 1)), b (String.sub v (i + 2) (j - i - 2))) with
        | Some lo, Some hi -> Itv (lo, hi)
        | _ -> Top)
    | _ -> Top
  else Top

let join a b =
  match (a, b) with
  | Bot, x | x, Bot -> x
  | Top, _ | _, Top -> Top
  | Itv (l1, h1), Itv (l2, h2) ->
      Itv ((match (l1, l2) with Some a, Some b -> Some (min a b) | _ -> None),
           (match (h1, h2) with Some a, Some b -> Some (max a b) | _ -> None))

let alarm_phrases =
  [ ("division by zero", 0); ("signed overflow", 1); ("invalid RHS operand for shift", 2);
    ("invalid LHS operand for left shift", 2); ("accessing out of bounds index", 4);
    ("out of bounds read", 4); ("out of bounds write", 4);
    ("accessing uninitialized left-value", 5); ("escaping addresses", 6);
    ("overflow in conversion from floating-point", 7); ("non-finite", 8); ("NaN", 8);
    ("pointer comparison", 9); ("pointer subtraction", 9) ]

let parse_eva (file : string) : (res * int list, string) result =
  if not (Sys.file_exists file) then Error "missing log"
  else
    let s = read_file file in
    if not (has s "====== VALUES COMPUTED ======") then Error "analysis did not complete"
    else
      let res =
        List.fold_left
          (fun acc l ->
            match find_sub l "Frama_C_show_each_res:" with
            | Some i -> join acc (parse_value (String.sub l (i + 22) (String.length l - i - 22)))
            | None -> acc)
          Bot (lines s) in
      let kinds =
        List.sort_uniq compare
          (List.filter_map (fun (ph, k) -> if has s ph then Some k else None) alarm_phrases) in
      Ok (res, kinds)

let read_truth (file : string) : (int * int, int) Hashtbl.t =
  let h = Hashtbl.create 1024 in
  List.iter
    (fun l -> try Scanf.sscanf l "R %d %d %d" (fun c j v -> Hashtbl.replace h (c, j) v) with _ -> ())
    (lines (read_file file));
  h

(* ------------------------------------------------------------------ *)
(* JSON                                                                *)
(* ------------------------------------------------------------------ *)

type json = S of string | I of int | B of bool | L of json list | O of (string * json) list

let rec js b ind = function
  | S s ->
      Buffer.add_char b '"';
      String.iter
        (fun ch ->
          match ch with
          | '"' -> Buffer.add_string b "\\\""
          | '\\' -> Buffer.add_string b "\\\\"
          | '\n' -> Buffer.add_string b "\\n"
          | c -> Buffer.add_char b c)
        s;
      Buffer.add_char b '"'
  | I n -> Buffer.add_string b (string_of_int n)
  | B v -> Buffer.add_string b (if v then "true" else "false")
  | L [] -> Buffer.add_string b "[]"
  | L l ->
      Buffer.add_string b "[\n";
      List.iteri
        (fun i x ->
          if i > 0 then Buffer.add_string b ",\n";
          Buffer.add_string b (ind ^ "  ");
          js b (ind ^ "  ") x)
        l;
      Buffer.add_string b ("\n" ^ ind ^ "]")
  | O [] -> Buffer.add_string b "{}"
  | O l ->
      Buffer.add_string b "{\n";
      List.iteri
        (fun i (k, x) ->
          if i > 0 then Buffer.add_string b ",\n";
          Buffer.add_string b (ind ^ "  ");
          js b "" (S k);
          Buffer.add_string b ": ";
          js b (ind ^ "  ") x)
        l;
      Buffer.add_string b ("\n" ^ ind ^ "}")

(* ------------------------------------------------------------------ *)
(* The comparison                                                      *)
(* ------------------------------------------------------------------ *)

type tally = {
  mutable eq : int; mutable rich_finer : int; mutable fc_finer : int; mutable incomp : int;
}

let tally () = { eq = 0; rich_finer = 0; fc_finer = 0; incomp = 0 }
let tally_json t =
  O [ ("equal", I t.eq); ("rich_engine_more_precise", I t.rich_finer);
      ("frama_c_more_precise", I t.fc_finer); ("incomparable", I t.incomp) ]

let count t = function
  | Equal -> t.eq <- t.eq + 1
  | FirstFiner -> t.rich_finer <- t.rich_finer + 1
  | SecondFiner -> t.fc_finer <- t.fc_finer + 1
  | Incomparable -> t.incomp <- t.incomp + 1

let check () =
  let getenv n d = try Sys.getenv n with Not_found -> d in
  let dir = getenv "DIFF_LOG_DIR" "." in
  let failures = ref [] in
  let fail fmt = Printf.ksprintf (fun s -> failures := s :: !failures) fmt in
  let divergences = ref [] in
  let gains = ref [] and losses = ref [] in
  let t_base = tally () and t_oct = tally () in
  let concrete = ref 0 and viol_rich = ref 0 and viol_fc = ref 0 and interp_checked = ref 0 in
  let eng_unsupported = ref 0 and eng_cmp = tally () in
  let eng_why : (string, int) Hashtbl.t = Hashtbl.create 4 in
  let al_agree = ref 0 and al_rich_more = ref 0 and al_fc_only = ref 0 and al_open = ref 0 in
  let al_fc_only_cases = ref [] in
  let oct_gain_rich = ref [] in
  let rows = ref [] in
  let do_set set (cs : case list) truth_file =
    let truth = read_truth truth_file in
    List.iteri
      (fun k (c : case) ->
        let id = k + 1 in
        let rich, rdef, rkinds, ropen = run_rich c in
        (* Regression expectations of the oracle. *)
        (match c.expect with
        | Some (lo, hi) when rich <> Itv (Some lo, Some hi) ->
            fail "%s: RichEngine_core returned %s, expected [%d..%d]" c.name (res_str rich) lo hi
        | _ -> ());
        (* Soundness against the concrete executions. *)
        let ins = safe_inputs c in
        let vals =
          List.mapi
            (fun j inp ->
              match Hashtbl.find_opt truth (id, j) with
              | None -> fail "%s: no concrete result for input %d" c.name j; 0
              | Some v ->
                  incr concrete;
                  if not (mem v rich) then (
                    incr viol_rich;
                    fail "%s: concrete result %d outside RichEngine_core %s" c.name v (res_str rich));
                  if set = "snip" then (
                    incr interp_checked;
                    if interp c inp <> v then fail "%s: interpreter and C disagree on input %d" c.name j);
                  v)
            ins in
        if ins = [] then fail "%s: no defined input" c.name;
        let eva tag t =
          match parse_eva (Printf.sprintf "%s/eva_%s_%d_%s.log" dir set id tag) with
          | Error why -> fail "%s: Eva (%s): %s" c.name tag why; (Top, [])
          | Ok (fc, kinds) ->
              List.iter
                (fun v ->
                  if not (mem v fc) then (
                    incr viol_fc;
                    fail "%s: concrete result %d outside Frama-C Eva (%s) %s" c.name v tag (res_str fc)))
                vals;
              let rel = relate rich fc in
              count t rel;
              (match rel with
              | SecondFiner | Incomparable ->
                  divergences :=
                    O [ ("program", S c.name); ("configuration", S tag);
                        ("class", S "precision_gap_of_rich_engine_core");
                        ("rich_engine_core", S (res_str rich)); ("frama_c", S (res_str fc)) ]
                    :: !divergences
              | _ -> ());
              (fc, kinds) in
        let fc_base, k_base = eva "base" t_base in
        let fc_oct, _ = eva "oct" t_oct in
        if relate rich fc_base = FirstFiner && relate rich fc_oct <> FirstFiner then
          oct_gain_rich := c.name :: !oct_gain_rich;
        (* Alarm classes against Eva (default domains). *)
        let fc_only = List.filter (fun k -> not (List.mem k rkinds)) k_base in
        if ropen then incr al_open
        else if fc_only <> [] then (
          incr al_fc_only;
          al_fc_only_cases := c.name :: !al_fc_only_cases;
          divergences :=
            O [ ("program", S c.name); ("configuration", S "base"); ("class", S "alarm_class_only_in_frama_c");
                ("alarm_classes", L (List.map (fun k -> I k) fc_only)) ]
            :: !divergences)
        else if List.length rkinds > List.length k_base then incr al_rich_more
        else incr al_agree;
        (* Engine_core. *)
        let eng =
          match run_engine c with
          | Error why ->
              incr eng_unsupported;
              Hashtbl.replace eng_why why (1 + try Hashtbl.find eng_why why with Not_found -> 0);
              if rich <> Top then gains := (c.name, "not expressible in Engine_core (" ^ why ^ ")") :: !gains;
              "unsupported: " ^ why
          | Ok er ->
              List.iter
                (fun v -> if not (mem v er) then fail "%s: concrete result %d outside Engine_core %s" c.name v (res_str er))
                vals;
              let rel = relate rich er in
              count eng_cmp rel;
              if rel = FirstFiner then gains := (c.name, res_str rich ^ " against " ^ res_str er) :: !gains;
              if rel = SecondFiner then losses := (c.name, res_str rich ^ " against " ^ res_str er) :: !losses;
              res_str er in
        if set = "oracle" then
          rows :=
            O [ ("id", I id); ("name", S c.name); ("inputs", I (List.length ins));
                ("rich_engine_core", S (res_str rich)); ("defined", B rdef);
                ("rich_alarm_classes", L (List.map (fun k -> I k) rkinds));
                ("frama_c_eva", S (res_str fc_base)); ("frama_c_eva_octagon", S (res_str fc_oct));
                ("frama_c_alarm_classes", L (List.map (fun k -> I k) k_base));
                ("engine_core", S eng) ]
            :: !rows)
      cs in
  let snips = snippets () in
  do_set "oracle" oracle (getenv "DIFF_ORACLE_TRUTH" "oracle_truth.txt");
  do_set "snip" snips (getenv "DIFF_SNIPPET_TRUTH" "snip_truth.txt");
  let passed = !failures = [] in
  let p = rich_params () in
  let report =
    O
      [ ("status", S (if passed then "passed" else "failed")); ("passed", B passed);
        ("frama_c_version", S (getenv "DIFF_FRAMAC_VERSION" "unknown"));
        ("seed", I (int_of_string (getenv "DIFF_SEED" "42")));
        ("random_cases", I (List.length snips));
        ("oracle", O [ ("programs", I (List.length oracle));
                       ("compilers", S "gcc -O2, gcc -O0, clang -O2, clang -O0 (-std=c99 -Wall -Wextra -Werror), identical outputs") ]);
        ("snippets", O [ ("programs", I (List.length snips));
                         ("sanitizers", S (getenv "DIFF_SANITIZERS" "none"));
                         ("interpreter_cross_checks", I !interp_checked) ]);
        ("parameters",
          O [ ("rich_loop_iterations", I (zi p.R.rq_iter)); ("rich_widening_delay", I (zi p.R.rq_delay));
              ("rich_call_depth", I (zi p.R.rq_depth));
              ("frama_c_base", S (getenv "DIFF_EVA_BASE" ""));
              ("frama_c_octagon", S (getenv "DIFF_EVA_OCT" "")) ]);
        ("soundness",
          O [ ("concrete_results_checked", I !concrete);
              ("outside_rich_engine_core", I !viol_rich); ("outside_frama_c", I !viol_fc) ]);
        ("precision_against_frama_c", O [ ("eva", tally_json t_base); ("eva_octagon", tally_json t_oct) ]);
        ("programs_where_only_the_octagon_run_matches_rich_engine_core", L (List.rev_map (fun s -> S s) !oct_gain_rich));
        ("alarm_classes_against_frama_c",
          O [ ("same_or_no_alarm", I !al_agree); ("more_classes_in_rich_engine_core", I !al_rich_more);
              ("rich_engine_core_all_alarms_fallback", I !al_open);
              ("class_only_in_frama_c", I !al_fc_only);
              ("class_only_in_frama_c_programs", L (List.rev_map (fun s -> S s) !al_fc_only_cases)) ]);
        ("precision_gains_over_engine_core",
          O [ ("programs", I (List.length oracle + List.length snips));
              ("not_expressible_in_engine_core", I !eng_unsupported);
              ("not_expressible_reasons",
                O (List.sort compare (Hashtbl.fold (fun k v acc -> (k, I v) :: acc) eng_why [])));
              ("comparable", I (eng_cmp.eq + eng_cmp.rich_finer + eng_cmp.fc_finer + eng_cmp.incomp));
              ("equal", I eng_cmp.eq); ("rich_engine_more_precise", I eng_cmp.rich_finer);
              ("engine_core_more_precise", I eng_cmp.fc_finer); ("incomparable", I eng_cmp.incomp);
              ("gains", L (List.rev_map (fun (n, w) -> O [ ("program", S n); ("gain", S w) ]) !gains));
              ("engine_core_more_precise_programs",
                L (List.rev_map (fun (n, w) -> O [ ("program", S n); ("result", S w) ]) !losses)) ]);
        ("defect_catalog", L (List.rev !divergences));
        ("known_bugs", L []);
        ("documented_preconditions", L []);
        ("failures", L (List.rev_map (fun s -> S s) !failures));
        ("oracle_programs", L (List.rev !rows)) ] in
  let b = Buffer.create 65536 in
  js b "" report;
  Buffer.add_char b '\n';
  let oc = open_out_bin (getenv "DIFF_OUT" "diff_report.json") in
  Buffer.output_buffer oc b;
  close_out oc;
  Printf.printf "[diff] %d programs, %d concrete results, %d failures; status %s\n"
    (List.length oracle + List.length snips) !concrete (List.length !failures)
    (if passed then "passed" else "failed");
  List.iter (fun s -> Printf.printf "[diff] FAILURE: %s\n" s) (List.rev !failures);
  if not passed then exit 1

let write file s =
  let oc = open_out_bin file in
  output_string oc s;
  close_out oc

let () =
  match Array.to_list Sys.argv with
  | [ _; "gen-oracle"; f ] ->
      write f (print_c "oracle" "C99 oracle of RichEngine_core (rich-engine-verified)." oracle)
  | [ _; "gen-snippets"; f ] ->
      write f (print_c "snip" "Seeded snippets of the RichEngine_core differential probe." (snippets ()))
  | [ _; "count"; "oracle" ] -> print_int (List.length oracle)
  | [ _; "count"; "snip" ] -> print_int (List.length (snippets ()))
  | [ _; "check" ] -> check ()
  | _ ->
      prerr_endline "usage: diff_probe (gen-oracle FILE | gen-snippets FILE | count SET | check)";
      exit 2
