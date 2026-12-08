(* Native harness over the extracted Cil_transform_core_rocq (run_diff.sh,
   built in cil-transform-rocq:local).

   Part E: exercises every one of the 36 exported api_* operations on
   deterministic pseudo-random inputs and prints one record per check
   (`E <op> ...`).  diff_driver.py (part_e) recomputes every record with an
   independent Python reference of the C99 semantics / of the audited
   upstream sources.  Internal agreement checks (lowering vs source
   semantics, unrolling vs loop) are printed as `E <op> ... ok=0|1`.

   Part D (model side): reads DIFF_D_SHAPES (lines DA/DB/DC/DD/DE written by
   diff_driver.py live) and prints the predictions of the _upstream and
   verified models (`DA ...`, ...) to DIFF_D_MODEL.

   Environment: DIFF_SEED, DIFF_E_OUT, DIFF_D_SHAPES, DIFF_D_MODEL,
   DIFF_E_ROUNDS (default 400). *)

module BigZ = Z
open Cil_transform_core_rocq

let z = BigZ.of_int
let zs = BigZ.to_string
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42
let rounds = try int_of_string (Sys.getenv "DIFF_E_ROUNDS") with _ -> 400
let rng = Random.State.make [| seed; 0x43544531 |]
let ri lo hi = lo + Random.State.int rng (hi - lo + 1)
let pick l = List.nth l (Random.State.int rng (List.length l))
let counts : (string, int) Hashtbl.t = Hashtbl.create 64
let tick name = Hashtbl.replace counts name (1 + (try Hashtbl.find counts name with Not_found -> 0))

(* ---------------------------------------------------------------------- *)
(* counted wrappers: every call of an api_* operation goes through here    *)
(* ---------------------------------------------------------------------- *)

let tmp k = tick "api_tmp"; api_tmp k
let conv k v = tick "api_conv"; api_conv k v
let uac a b = tick "api_uac"; api_uac a b
let binop o k1 a k2 b = tick "api_binop_eval"; api_binop_eval o k1 a k2 b
let run tl orc fuel s init obs = tick "api_run"; api_run tl orc fuel s init obs
let asg_src tl orc x r init obs = tick "api_asg_src"; api_asg_src tl orc x r init obs
let lower tl x r = tick "api_lower"; api_lower tl x r
let lower_up tl x r = tick "api_lower_upstream"; api_lower_upstream tl x r
let collapse a b = tick "api_collapse"; api_collapse a b
let collapse_up a b = tick "api_collapse_upstream"; api_collapse_upstream a b
let asgop_src tl o x e init obs = tick "api_asgop_src"; api_asgop_src tl o x e init obs
let lower_asgop o x e = tick "api_lower_asgop"; api_lower_asgop o x e
let postinc_src tl y x d init obs = tick "api_postinc_src"; api_postinc_src tl y x d init obs
let lower_postinc tl y x d = tick "api_lower_postinc"; api_lower_postinc tl y x d
let unroll k lb lc body = tick "api_unroll"; api_unroll k lb lc body
let entry tr n k = tick "api_entry"; api_entry tr n k
let entry_up tr n k = tick "api_entry_upstream"; api_entry_upstream tr n k
let inv i tr n len = tick "api_inv_obligations"; api_inv_obligations i tr n len
let inv_up i tr n len = tick "api_inv_obligations_upstream"; api_inv_obligations_upstream i tr n len
let copy_name sc b k = tick "api_copy_name"; api_copy_name sc b k
let copy_name_up sc b k = tick "api_copy_name_upstream"; api_copy_name_upstream sc b k
let retarget s l b c = tick "api_retarget"; api_retarget s l b c
let retarget_up s l b c = tick "api_retarget_upstream"; api_retarget_upstream s l b c
let labelled s = tick "api_labelled"; api_labelled s
let dispatch it v = tick "api_dispatch"; api_dispatch it v
let dispatch_up it v = tick "api_dispatch_upstream"; api_dispatch_upstream it v
let eval_pred e p = tick "api_eval_pred"; api_eval_pred e p
let inline_pred l p = tick "api_inline_pred"; api_inline_pred l p
let inline_pred_up l p = tick "api_inline_pred_upstream"; api_inline_pred_upstream l p
let inline_req l r = tick "api_inline_requires"; api_inline_requires l r
let inline_req_up l r = tick "api_inline_requires_upstream"; api_inline_requires_upstream l r
let sf c = tick "api_sf"; api_sf c
let sf_up c = tick "api_sf_upstream"; api_sf_upstream c
let sf_pre c x = tick "api_sf_pre"; api_sf_pre c x
let sf_allowed c x y = tick "api_sf_allowed"; api_sf_allowed c x y
let sf_no_special c x = tick "api_sf_no_special"; api_sf_no_special c x
let oneret r l s = tick "api_oneret"; api_oneret r l s
let resolve_sep p i x = tick "api_resolve_sep"; api_resolve_sep p i x
let merge p = tick "api_merge"; api_merge p
let rename_ref p i x = tick "api_rename_ref"; api_rename_ref p i x
let lookup m n = tick "api_lookup"; api_lookup m n
let keep_closure f g r = tick "api_keep_closure"; api_keep_closure f g r

(* ---------------------------------------------------------------------- *)
(* printing                                                                *)
(* ---------------------------------------------------------------------- *)

let kname = function
  | KBool -> "bool" | KChar -> "char" | KUChar -> "uchar" | KShort -> "short"
  | KUShort -> "ushort" | KInt -> "int" | KUInt -> "uint" | KLong -> "long"
  | KULong -> "ulong" | KBits (s, w) -> (if s then "bfs" else "bfu") ^ zs w

let kparse s =
  match s with
  | "bool" -> KBool | "char" -> KChar | "uchar" -> KUChar | "short" -> KShort
  | "ushort" -> KUShort | "int" -> KInt | "uint" -> KUInt | "long" -> KLong
  | "ulong" -> KULong
  | _ when String.length s > 3 && String.sub s 0 2 = "bf" ->
    KBits (s.[2] = 's', BigZ.of_string (String.sub s 3 (String.length s - 3)))
  | _ -> failwith ("kind " ^ s)

let oname = function
  | OAdd -> "add" | OSub -> "sub" | OMul -> "mul" | ODiv -> "div" | OMod -> "mod"
  | OShl -> "shl" | OShr -> "shr" | OAnd -> "and" | OOr -> "or" | OXor -> "xor"
  | OLt -> "lt" | OLe -> "le" | OGt -> "gt" | OGe -> "ge" | OEq -> "eq" | ONe -> "ne"

let all_ops = [ OAdd; OSub; OMul; ODiv; OMod; OShl; OShr; OAnd; OOr; OXor; OLt; OLe; OGt; OGe; OEq; ONe ]
let arith_ops = [ OAdd; OSub; OMul; ODiv; OMod; OShl; OShr; OAnd; OOr; OXor ]

let rec pe = function
  | PConst (v, k) -> Printf.sprintf "(c %s %s)" (zs v) (kname k)
  | PLv (x, _) -> Printf.sprintf "(v %s)" (zs x)
  | PBin (o, a, b) -> Printf.sprintf "(b %s %s %s)" (oname o) (pe a) (pe b)
  | PNot a -> Printf.sprintf "(not %s)" (pe a)
  | PCast (k, a) -> Printf.sprintf "(cast %s %s)" (kname k) (pe a)

let rec pr = function
  | RPure e -> Printf.sprintf "(pure %s)" (pe e)
  | RCond (c, a, b) -> Printf.sprintf "(cond %s %s %s)" (pe c) (pr a) (pr b)
  | RCall (f, args, k) ->
    Printf.sprintf "(call %s %s [%s])" (zs f) (kname k) (String.concat " " (List.map pe args))
  | RAnd (a, r) -> Printf.sprintf "(and %s %s)" (pe a) (pr r)
  | ROr (a, r) -> Printf.sprintf "(or %s %s)" (pe a) (pr r)

let pzl l = "[" ^ String.concat "," (List.map zs l) ^ "]"
let pzo = function Some v -> zs v | None -> "none"
let b01 b = if b then "1" else "0"
let pnat_opt = function Some i -> string_of_int i | None -> "-1"

let pobs = function
  | Some ((o, v), tr) ->
    let os = match o with
      | ONormal -> "normal" | OBreak -> "break" | OContinue -> "continue"
      | OGoto l -> "goto" ^ zs l | OReturn _ -> "return" in
    Printf.sprintf "%s:%s:%d" os (pzl v) (List.length tr)
  | None -> "none"

let out_e = open_out (try Sys.getenv "DIFF_E_OUT" with Not_found -> "probe_e.txt")
let emit fmt = Printf.ksprintf (fun s -> output_string out_e s; output_char out_e '\n') fmt

(* ---------------------------------------------------------------------- *)
(* generators                                                              *)
(* ---------------------------------------------------------------------- *)

let base_kinds = [ KBool; KChar; KUChar; KShort; KUShort; KInt; KUInt; KLong; KULong ]

let rand_kind () =
  if ri 0 3 = 0 then KBits (ri 0 1 = 0, z (pick [ 1; 2; 5; 7; 8; 15; 16; 17; 31; 32; 33; 63; 64 ]))
  else pick base_kinds

let range k =
  let w = BigZ.to_int (ik_bits k) in
  match k with
  | KBool -> (BigZ.zero, BigZ.one)
  | _ ->
    if ik_signed k then (BigZ.neg (BigZ.shift_left BigZ.one (w - 1)), BigZ.pred (BigZ.shift_left BigZ.one (w - 1)))
    else (BigZ.zero, BigZ.pred (BigZ.shift_left BigZ.one w))

let rand_val k =
  let lo, hi = range k in
  match ri 0 5 with
  | 0 -> lo
  | 1 -> hi
  | 2 -> BigZ.zero
  | 3 -> if BigZ.leq lo BigZ.minus_one then BigZ.minus_one else BigZ.one
  | 4 -> BigZ.min hi (z (ri 0 70))
  | _ ->
    let span = BigZ.succ (BigZ.sub hi lo) in
    let r = BigZ.of_int64 (Random.State.int64 rng Int64.max_int) in
    BigZ.add lo (BigZ.erem r span)

(* variables 1..4 with random kinds; temporaries declared for every kind *)
let all_kinds_for_tmp = base_kinds @ [ KBits (true, z 8); KBits (false, z 8) ]

let rand_env () =
  let vars = List.map (fun i -> (z i, rand_kind ())) [ 1; 2; 3; 4 ] in
  let tl = vars in
  let init = List.map (fun (x, k) -> (x, rand_val k)) vars in
  (tl, init)

let rec rand_pexpr tl d =
  let var () = let (x, _) = pick tl in pVar x in
  if d <= 0 then (if ri 0 1 = 0 then var () else let k = pick base_kinds in PConst (rand_val k, k))
  else match ri 0 5 with
    | 0 | 1 -> var ()
    | 2 -> let k = pick base_kinds in PConst (rand_val k, k)
    | 3 -> PBin (pick all_ops, rand_pexpr tl (d - 1), rand_pexpr tl (d - 1))
    | 4 -> PNot (rand_pexpr tl (d - 1))
    | _ -> PCast (rand_kind (), rand_pexpr tl (d - 1))

let rec rand_rhs tl d =
  if d <= 0 then RPure (rand_pexpr tl 1)
  else match ri 0 5 with
    | 0 -> RPure (rand_pexpr tl 2)
    | 1 | 2 -> RCond (rand_pexpr tl 1, rand_rhs tl (d - 1), rand_rhs tl (d - 1))
    | 3 -> let rk = pick base_kinds in RCall (z (ri 1 3), [ rand_pexpr tl 1 ], rk)
    | 4 -> RAnd (rand_pexpr tl 1, rand_rhs tl (d - 1))
    | _ -> ROr (rand_pexpr tl 1, rand_rhs tl (d - 1))

let rec calls_of = function
  | RCall (_, _, k) -> [ k ]
  | RCond (_, a, b) -> calls_of a @ calls_of b
  | RAnd (_, r) | ROr (_, r) -> calls_of r
  | RPure _ -> []

(* oracle values in range of every call kind of r (calls_wt) *)
let orc_for r =
  let ks = calls_of r in
  match ks with
  | [] -> []
  | k :: rest when List.for_all (fun k' -> k' = k) rest -> List.map rand_val ks
  | _ -> List.map (fun _ -> z (ri 0 1)) ks

let tmp_env tl = List.map (fun k -> (tmp k, k)) (all_kinds_for_tmp @ List.map snd tl)

(* ---------------------------------------------------------------------- *)
(* Part E                                                                  *)
(* ---------------------------------------------------------------------- *)

let part_e_types () =
  List.iter (fun k -> emit "E tmp %s %s" (kname k) (zs (tmp k))) (all_kinds_for_tmp @ [ KBits (true, z 3); KBits (false, z 31) ]);
  for _ = 1 to rounds * 4 do
    let k = rand_kind () in
    let v = match ri 0 2 with
      | 0 -> rand_val k
      | 1 -> BigZ.of_int64 (Random.State.int64 rng Int64.max_int)
      | _ -> BigZ.neg (BigZ.shift_left (z (ri 0 100000)) (ri 0 70)) in
    emit "E conv %s %s %s" (kname k) (zs v) (zs (conv k v))
  done;
  List.iter (fun a -> List.iter (fun b -> emit "E uac %s %s %s" (kname a) (kname b) (kname (uac a b))) (base_kinds @ [ KBits (true, z 7); KBits (false, z 32); KBits (false, z 40) ]))
    (base_kinds @ [ KBits (true, z 7); KBits (false, z 32); KBits (false, z 40) ]);
  for _ = 1 to rounds * 4 do
    let k1 = rand_kind () and k2 = rand_kind () and o = pick all_ops in
    let a = rand_val k1 in
    let b = if (o = OShl || o = OShr) && ri 0 1 = 0 then z (ri (-2) 66) else rand_val k2 in
    let r = binop o k1 a k2 b in
    emit "E binop_eval %s %s %s %s %s %s" (oname o) (kname k1) (zs a) (kname k2) (zs b)
      (match r with Some (v, k) -> zs v ^ " " ^ kname k | None -> "none -")
  done

let pset tl = String.concat "," (List.map (fun (x, k) -> zs x ^ ":" ^ kname k) tl)
let pinit l = String.concat "," (List.map (fun (x, v) -> zs x ^ ":" ^ zs v) l)

let part_e_lower () =
  for _ = 1 to rounds * 2 do
    let (tl, init) = rand_env () in
    let x = z 1 in
    let r = rand_rhs tl 3 in
    let orc = orc_for r in
    let tlt = tl @ tmp_env tl in
    let src = asg_src tlt orc x r init [ x ] in
    let ver = run tlt orc 100 (lower tlt x r) init [ x ] in
    let up = run tlt orc 100 (lower_up tlt x r) init [ x ] in
    let srcv = match src with Some (v, tr) -> Printf.sprintf "%s:%d" (pzl v) (List.length tr) | None -> "none" in
    let ok = match src, ver with
      | Some (v, tr), Some ((ONormal, v'), tr') -> v = v' && tr = tr'
      | None, _ -> true
      | _ -> false in
    emit "E asg | %s | %s | %s | %s | src=%s ver=%s up=%s ok=%s" (pset tl) (pinit init) (pzl orc) (pr r) srcv
      (pobs ver) (pobs up) (b01 ok)
  done;
  (* targeted shapes: x = c ? a : b (nested), x = c ? g() : b, x = g() *)
  for _ = 1 to rounds * 2 do
    let (tl, init) = rand_env () in
    let x = z 1 in
    let leaf () = if ri 0 3 = 0 then RCall (z 5, [], pick base_kinds) else RPure (pVar (z (ri 2 4))) in
    let r = match ri 0 2 with
      | 0 -> RCond (pVar (z (ri 2 4)), leaf (), leaf ())
      | 1 -> RCond (pVar (z 2), RCond (pVar (z 3), leaf (), leaf ()), leaf ())
      | _ -> RCall (z 5, [], pick base_kinds) in
    let orc = orc_for r in
    let tlt = tl @ tmp_env tl in
    let src = asg_src tlt orc x r init [ x ] in
    let ver = run tlt orc 100 (lower tlt x r) init [ x ] in
    let up = run tlt orc 100 (lower_up tlt x r) init [ x ] in
    let srcv = match src with Some (v, tr) -> Printf.sprintf "%s:%d" (pzl v) (List.length tr) | None -> "none" in
    let ok = match src, ver with
      | Some (v, tr), Some ((ONormal, v'), tr') -> v = v' && tr = tr'
      | None, _ -> true
      | _ -> false in
    emit "E asg | %s | %s | %s | %s | src=%s ver=%s up=%s ok=%s" (pset tl) (pinit init) (pzl orc) (pr r) srcv
      (pobs ver) (pobs up) (b01 ok)
  done;
  for _ = 1 to rounds do
    let (tl, init) = rand_env () in
    let x = z 1 and o = pick arith_ops in
    let e = rand_pexpr tl 1 in
    let src = asgop_src tl o x e init [ x ] in
    let low = run tl [] 10 (lower_asgop o x e) init [ x ] in
    let ok = match src, low with
      | Some v, Some ((ONormal, v'), _) -> v = v'
      | None, _ -> true
      | _ -> false in
    emit "E asgop | %s | %s | %s %s | src=%s ok=%s" (pset tl) (pinit init) (oname o) (pe e)
      (match src with Some v -> pzl v | None -> "none") (b01 ok)
  done;
  for _ = 1 to rounds do
    let (tl, init) = rand_env () in
    let y = z 2 and x = z 1 and d = z (pick [ 1; -1 ]) in
    let tlt = tl @ tmp_env tl in
    let src = postinc_src tlt y x d init [ x; y ] in
    let low = run tlt [] 10 (lower_postinc tlt y x d) init [ x; y ] in
    let ok = match src, low with
      | Some v, Some ((ONormal, v'), _) -> v = v'
      | None, _ -> true
      | _ -> false in
    emit "E postinc | %s | %s | %s | src=%s ok=%s" (pset tl) (pinit init) (zs d)
      (match src with Some v -> pzl v | None -> "none") (b01 ok)
  done

(* loop bodies over x (int, var 1) and y (var 2) with break / continue *)
let rand_body () =
  let x = z 1 and y = z 2 in
  let cmp () = PBin (pick [ OGe; OEq; OLt; OGt ], pVar x, PConst (z (ri 0 9), KInt)) in
  let inc = ([], SSet (x, PConst (z 0, KInt), PBin (OAdd, pVar x, PConst (z (ri 1 3), KInt)))) in
  let acc = ([], SSet (y, PConst (z 0, KInt), PBin (OAdd, PBin (OMul, pVar y, PConst (z 3, KInt)), pVar x))) in
  let guard = ([], SIf (PBin (OGe, pVar x, PConst (z (ri 6 14), KInt)), SBreak, SSkip)) in
  let jump () = ([], SIf (cmp (), pick [ SBreak; SContinue; SSkip ], pick [ SSkip; SContinue ])) in
  let blk () = ([], SBlock [ ([], SIf (cmp (), SContinue, SSkip)); acc ]) in
  let extra = List.init (ri 0 3) (fun _ -> pick [ jump (); blk (); acc ]) in
  guard :: inc :: (extra @ [ acc ])

let part_e_unroll () =
  for _ = 1 to rounds do
    let body = rand_body () in
    let tl = [ (z 1, KInt); (z 2, KUInt) ] in
    let init = [ (z 1, z (ri 0 4)); (z 2, z 0) ] in
    let loop = run tl [] 400 (SLoop body) init [ z 1; z 2 ] in
    List.iter (fun k ->
        let u = run tl [] 400 (unroll k (z 90) (z 91) body) init [ z 1; z 2 ] in
        emit "E unroll %d loop=%s unr=%s ok=%s" k (pobs loop) (pobs u) (b01 (u = loop && loop <> None)))
      [ 0; 1; 2; 3; ri 4 9 ]
  done

let part_e_annot () =
  for _ = 1 to rounds do
    let n = ri 0 4 and k = ri 0 7 and a = ri (-5) 5 and b = ri 1 4 in
    let tr i = z (a + b * i) in
    emit "E entry %d %d %d %d %s %s" a b n k (zs (entry tr n k)) (zs (entry_up tr n k));
    let len = ri 0 8 and thr = ri (-6) 8 in
    let i v = BigZ.leq (z thr) v in
    emit "E inv %d %d %d %d %d %s %s" a b n len thr (b01 (inv i tr n len)) (b01 (inv_up i tr n len))
  done;
  for _ = 1 to rounds do
    let base = z (ri 1 3) and k = z (ri 1 6) in
    let scope = List.init (ri 0 4) (fun _ -> (z (ri 1 3), if ri 0 3 = 0 then None else Some (z (ri 0 7)))) in
    let pn (b, s) = zs b ^ ":" ^ (match s with Some v -> zs v | None -> "-") in
    emit "E copy_name %s %s %s %s %s" (String.concat "," (List.map pn scope)) (zs base) (zs k)
      (pn (copy_name scope base k)) (pn (copy_name_up scope base k))
  done;
  for _ = 1 to rounds do
    let ids = [ 1; 2; 3; 4 ] in
    let labels = List.filter_map (fun i -> if ri 0 2 = 0 then None else Some (z i, List.init (ri 0 2) (fun j -> z (10 * i + j)))) ids in
    let gotos = List.init (ri 0 3) (fun _ -> z (pick ids)) in
    let s = { ls_labels = labels; ls_gotos = gotos } in
    let lid = z (pick ids) and bid = z (ri 5 6) in
    let copies = List.init (ri 0 3) (fun _ -> if ri 0 1 = 0 then lid else z (pick ids)) in
    let ps st = String.concat ";" (List.map (fun (i, l) -> zs i ^ ":" ^ pzl l) st.ls_labels) ^ "|" ^ pzl st.ls_gotos in
    let v = retarget s lid bid copies and u = retarget_up s lid bid copies in
    emit "E retarget %s %s %s %s => %s => %s labelled %s %s %s" (ps s) (zs lid) (zs bid) (pzl copies) (ps v) (ps u)
      (b01 (labelled s)) (b01 (labelled v)) (b01 (labelled u))
  done

let pslab = function LCase v -> "c" ^ zs v | LDefault -> "d" | LUser l -> "u" ^ zs l
let pitems items = String.concat ";" (List.map (fun ls -> if ls = [] then "-" else String.concat "," (List.map pslab ls)) items)

let rand_items () =
  let n = ri 1 5 in
  let used = ref [] in
  let dflt = ref false in
  ignore used; ignore dflt;
  let rec mk i acc cases has_d =
    if i = n then List.rev acc
    else
      let nl = ri 0 3 in
      let rec labs j l cs hd =
        if j = nl then (List.rev l, cs, hd)
        else match ri 0 3 with
          | 0 when not hd -> labs (j + 1) (LDefault :: l) cs true
          | 1 -> labs (j + 1) (LUser (z (ri 1 9)) :: l) cs hd
          | _ ->
            let v = ri 0 5 in
            if List.mem v cs then labs (j + 1) l cs hd else labs (j + 1) (LCase (z v) :: l) (v :: cs) hd in
      let (ls, cs, hd) = labs 0 [] cases has_d in
      mk (i + 1) (ls :: acc) cs hd in
  mk 0 [] [] false

let part_e_dispatch () =
  for _ = 1 to rounds * 2 do
    let items = rand_items () in
    for v = -1 to 6 do
      emit "E dispatch %s %d %s %s" (pitems items) v (pnat_opt (dispatch items (z v))) (pnat_opt (dispatch_up items (z v)))
    done
  done

let palab = function APre -> "pre" | AHere -> "here" | ALab k -> "lab" ^ zs k
let rec pt = function
  | TConst v -> "(c " ^ zs v ^ ")"
  | TAt (x, l) -> "(at " ^ zs x ^ " " ^ palab l ^ ")"
  | TAdd (a, b) -> "(add " ^ pt a ^ " " ^ pt b ^ ")"
let rec pp = function
  | ATrue -> "T"
  | AEq (a, b) -> "(eq " ^ pt a ^ " " ^ pt b ^ ")"
  | ALe (a, b) -> "(le " ^ pt a ^ " " ^ pt b ^ ")"
  | AAnd (p, q) -> "(and " ^ pp p ^ " " ^ pp q ^ ")"
  | ANot p -> "(not " ^ pp p ^ ")"

let rand_lab () = match ri 0 2 with 0 -> APre | 1 -> AHere | _ -> ALab (z (ri 1 3))
let rec rand_term d =
  if d <= 0 || ri 0 2 = 0 then (if ri 0 1 = 0 then TConst (z (ri (-5) 20)) else TAt (z (ri 1 3), rand_lab ()))
  else TAdd (rand_term (d - 1), rand_term (d - 1))
let rec rand_pred d =
  if d <= 0 then (match ri 0 2 with 0 -> ATrue | 1 -> AEq (rand_term 1, rand_term 1) | _ -> ALe (rand_term 1, rand_term 1))
  else match ri 0 4 with
    | 0 -> AEq (rand_term 2, rand_term 2)
    | 1 -> ALe (rand_term 2, rand_term 2)
    | 2 -> AAnd (rand_pred (d - 1), rand_pred (d - 1))
    | 3 -> ANot (rand_pred (d - 1))
    | _ -> ATrue

(* environment: value of x at label l *)
let env_val l x =
  let lc = match l with APre -> 1 | AHere -> 2 | ALab k -> 3 + BigZ.to_int k in
  BigZ.of_int ((BigZ.to_int x * 7 + lc * 3) mod 11)

let part_e_inline () =
  for _ = 1 to rounds * 2 do
    let p = rand_pred 3 and l = z (ri 4 6) in
    let v = inline_pred l p and u = inline_pred_up l p in
    emit "E inline %s %s => %s => %s eval %s %s %s" (zs l) (pp p) (pp v) (pp u)
      (b01 (eval_pred env_val p)) (b01 (eval_pred env_val v)) (b01 (eval_pred env_val u))
  done;
  for _ = 1 to rounds do
    let l = z (ri 4 6) in
    let reqs = List.init (ri 0 3) (fun _ -> rand_pred 2) in
    let v = inline_req l reqs and u = inline_req_up l reqs in
    let pl ps = "[" ^ String.concat " ; " (List.map pp ps) ^ "]" in
    emit "E inline_req %s %s => %s => %s" (zs l) (pl reqs) (pl v) (pl u)
  done

(* special-float contracts over atoms on x *)
type atom = Lt of int | Ge of int | Gt of int
let aeval a x = match a with Lt n -> BigZ.lt x (z n) | Ge n -> BigZ.geq x (z n) | Gt n -> BigZ.gt x (z n)
let patom = function Lt n -> Printf.sprintf "lt%d" n | Ge n -> Printf.sprintf "ge%d" n | Gt n -> Printf.sprintf "gt%d" n
let rand_atom () = match ri 0 2 with 0 -> Lt (ri (-12) 6) | 1 -> Ge (ri (-12) 6) | _ -> Gt (ri (-20) 4)
let passg = function None -> "any" | Some l -> "{" ^ String.concat "," (List.map zs l) ^ "}"

type bspec = { assumes : atom; reqs : atom list; special : bool; assigns : ident list option }
type cspec = { creqs : atom list; cassigns : ident list option; bhvs : bspec list; cd : bool }

let to_ctr c = {
  c_requires = List.map aeval c.creqs; c_assigns = c.cassigns; c_cd = c.cd;
  c_bhvs = List.map (fun b -> { b_assumes = aeval b.assumes; b_requires = List.map aeval b.reqs;
                                b_special = b.special; b_assigns = b.assigns }) c.bhvs }

let pcspec c =
  let pb b = Printf.sprintf "%s/%s/%s/%s" (patom b.assumes) (String.concat "+" (List.map patom b.reqs))
      (b01 b.special) (passg b.assigns) in
  Printf.sprintf "%s|%s|%s|%s" (String.concat "+" (List.map patom c.creqs)) (passg c.cassigns)
    (String.concat "&" (List.map pb c.bhvs)) (b01 c.cd)

let rand_assigns () = match ri 0 2 with 0 -> None | 1 -> Some [] | _ -> Some [ z (ri 1 2) ]
let rand_cspec () = {
  creqs = List.init (ri 0 1) (fun _ -> rand_atom ()); cassigns = rand_assigns (); cd = ri 0 1 = 0;
  bhvs = List.init (ri 0 3) (fun _ -> { assumes = rand_atom (); reqs = List.init (ri 0 2) (fun _ -> rand_atom ());
                                         special = ri 0 1 = 0; assigns = rand_assigns () }) }

let xs = List.map z [ -25; -12; -10; -6; -3; -1; 0; 1; 2; 4; 7 ]
let vec f = String.concat "" (List.map (fun x -> b01 (f x)) xs)

let part_e_sf () =
  for _ = 1 to rounds * 2 do
    let cs = rand_cspec () in
    let c = to_ctr cs in
    let v = sf c and u = sf_up c in
    let al t y = vec (fun x -> sf_allowed t x y) in
    emit "E sf %s pre=%s,%s,%s ns=%s al1=%s,%s,%s al2=%s,%s,%s shape=%d,%s,%d,%s;%d,%s,%d,%s" (pcspec cs)
      (vec (sf_pre c)) (vec (sf_pre v)) (vec (sf_pre u)) (vec (sf_no_special c))
      (al c (z 1)) (al v (z 1)) (al u (z 1)) (al c (z 2)) (al v (z 2)) (al u (z 2))
      (List.length v.c_requires) (passg v.c_assigns) (List.length v.c_bhvs) (b01 v.c_cd)
      (List.length u.c_requires) (passg u.c_assigns) (List.length u.c_bhvs) (b01 u.c_cd)
  done

let part_e_collapse () =
  let ks = base_kinds @ [ KBits (false, z 8); KBits (true, z 8); KBits (false, z 1); KBits (true, z 32); KBits (false, z 16) ] in
  List.iter (fun lv -> List.iter (fun f -> emit "E collapse %s %s %s %s" (kname lv) (kname f) (b01 (collapse lv f)) (b01 (collapse_up lv f))) base_kinds) ks

(* single return: bodies over x (var 4, int) returning constants or x *)
let rand_ret_body () =
  let x = z 4 in
  let ret () = SReturn (Some (if ri 0 1 = 0 then PConst (z (pick [ -1; 0; 7; 255; 300; 70000; -129 ]), KInt) else pVar x)) in
  let cmp () = PBin (pick [ OLt; OGe; OEq ], pVar x, PConst (z (ri (-2) 4), KInt)) in
  let inc = ([], SSet (x, PConst (z 0, KInt), PBin (OAdd, pVar x, PConst (z 1, KInt)))) in
  let rec st d =
    if d <= 0 then pick [ ret (); SSkip; snd inc ]
    else match ri 0 4 with
      | 0 -> SIf (cmp (), st (d - 1), st (d - 1))
      | 1 -> SBlock [ ([], st (d - 1)); inc; ([], st (d - 1)) ]
      | 2 -> SLoop [ ([], SIf (PBin (OGe, pVar x, PConst (z 6, KInt)), pick [ SBreak; ret () ], SSkip)); inc; ([], st (d - 1)) ]
      | _ -> ret () in
  SBlock [ ([], st 3); ([], ret ()) ]

let part_e_oneret () =
  for _ = 1 to rounds do
    let rk = pick base_kinds in
    let r = z 50 and lret = z 77 in
    let s = rand_ret_body () in
    let init = [ (z 4, z (ri (-3) 5)) ] in
    let tl = [ (r, rk); (z 4, KInt) ] in
    let po = function
      | Some ((OReturn (Some v), _), _) -> "ret:" ^ zs v
      | Some ((o, _), _) -> (match o with ONormal -> "normal" | OBreak -> "break" | OContinue -> "continue" | OGoto _ -> "goto" | OReturn None -> "retnone" | OReturn (Some _) -> "?")
      | None -> "none" in
    let o = run tl [] 200 s init [] and t = run tl [] 400 (oneret r lret s) init [] in
    emit "E oneret %s %s %s" (kname rk) (po o) (po t)
  done

let pdef = function GInit v -> "i" ^ zs v | GTentative -> "t" | GExtern -> "e"
let rand_tu () =
  List.init (ri 0 3) (fun _ -> { g_name = z (ri 1 3); g_static = ri 0 2 = 0;
                                 g_def = (match ri 0 2 with 0 -> GInit (z (ri 1 9)) | 1 -> GTentative | _ -> GExtern) })
  |> List.filter (fun d -> not (d.g_static && d.g_def = GExtern))

let part_e_merge () =
  for _ = 1 to rounds do
    let p = List.init (ri 1 3) (fun _ -> rand_tu ()) in
    let pp = String.concat "|" (List.map (fun u -> String.concat "," (List.map (fun d -> zs d.g_name ^ (if d.g_static then "s" else "x") ^ pdef d.g_def) u)) p) in
    let m = merge p in
    let cells = List.concat (List.mapi (fun i _ -> List.map (fun x ->
        let sep = resolve_sep p i (z x) in
        let mv = lookup m (rename_ref p i (z x)) in
        Printf.sprintf "%d.%d=%s/%s" i x (pzo sep) (pzo mv)) [ 1; 2; 3 ]) p) in
    emit "E merge %s => %s" (if pp = "" then "-" else pp) (String.concat " " cells)
  done;
  for _ = 1 to rounds do
    let nodes = [ 1; 2; 3; 4; 5; 6 ] in
    let g = List.map (fun n -> (z n, List.init (ri 0 2) (fun _ -> z (pick nodes)))) nodes in
    let roots = List.init (ri 0 2) (fun _ -> z (pick nodes)) in
    let pg = String.concat ";" (List.map (fun (n, l) -> zs n ^ ":" ^ pzl l) g) in
    emit "E keep %s %s %s" pg (pzl roots) (match keep_closure 20 g roots with Some k -> pzl (List.sort BigZ.compare k) | None -> "none")
  done

(* ---------------------------------------------------------------------- *)
(* Part D (model side)                                                     *)
(* ---------------------------------------------------------------------- *)

let rec chain = function PCast (k, e) -> kname k :: chain e | _ -> []
let branch_chains = function
  | SIf (_, SSet (_, _, e2), SSet (_, _, e3)) -> (String.concat "," (chain e2), String.concat "," (chain e3))
  | _ -> ("?", "?")

let split c s = String.split_on_char c s |> List.filter (fun x -> x <> "")

let parse_items s =
  List.map (fun it -> if it = "-" then [] else
               List.map (fun l -> match l.[0] with
                   | 'c' -> LCase (BigZ.of_string (String.sub l 1 (String.length l - 1)))
                   | 'd' -> LDefault
                   | _ -> LUser (BigZ.of_string (String.sub l 1 (String.length l - 1)))) (split ',' it))
    (String.split_on_char ';' s)

let part_d () =
  match Sys.getenv_opt "DIFF_D_SHAPES" with
  | None -> ()
  | Some path ->
    let ic = open_in path in
    let oc = open_out (try Sys.getenv "DIFF_D_MODEL" with Not_found -> "d_model.txt") in
    let w fmt = Printf.ksprintf (fun s -> output_string oc s; output_char oc '\n') fmt in
    (try
       while true do
         let line = input_line ic in
         match split ' ' line with
         | [ "DA"; id; l; t2; t3; c; v2; v3 ] ->
           let tl = [ (z 1, kparse l); (z 2, kparse t2); (z 3, kparse t3); (z 4, KInt) ] in
           let init = [ (z 2, BigZ.of_string v2); (z 3, BigZ.of_string v3); (z 4, BigZ.of_string c) ] in
           let r = RCond (pVar (z 4), RPure (pVar (z 2)), RPure (pVar (z 3))) in
           let su = lower_up tl (z 1) r and sv = lower tl (z 1) r in
           let one s = match run tl [] 20 s init [ z 1 ] with Some ((_, [ v ]), _) -> zs v | _ -> "none" in
           let src = match asg_src tl [] (z 1) r init [ z 1 ] with Some ([ v ], _) -> zs v | _ -> "none" in
           let (u2, u3) = branch_chains su and (v2c, v3c) = branch_chains sv in
           w "DA %s %s %s %s up=%s ver=%s src=%s chu=%s/%s chv=%s/%s" id c v2 v3 (one su) (one sv) src u2 u3 v2c v3c
         | [ "DB"; id; l; f ] -> w "DB %s up=%s ver=%s" id (b01 (collapse_up (kparse l) (kparse f))) (b01 (collapse (kparse l) (kparse f)))
         | [ "DC"; id; items; v ] ->
           let it = parse_items items in
           w "DC %s %s up=%s ver=%s" id v (pnat_opt (dispatch_up it (BigZ.of_string v))) (pnat_opt (dispatch it (BigZ.of_string v)))
         | [ "DD"; id; n; len ] ->
           let n = int_of_string n and len = int_of_string len in
           let tr k = z (1000 + k) in
           let ks = List.init len (fun k -> k) in
           let rew = List.length (List.filter (fun k -> BigZ.equal (entry_up tr n k) (tr 0)) ks) in
           let verrew = List.length (List.filter (fun k -> BigZ.equal (entry tr n k) (tr 0)) ks) in
           (* invariant obligations: count the iterations whose check the
              upstream model skips (I = false everywhere) *)
           let skipped = List.length (List.filter (fun k -> inv_up (fun _ -> false) tr n (k + 1)) ks) in
           let vskipped = List.length (List.filter (fun k -> inv (fun _ -> false) tr n (k + 1)) ks) in
           w "DD %s rew=%d res=%d verrew=%d invskip=%d vinvskip=%d" id rew (len - rew) verrew skipped vskipped
         | [ "DF"; id; enc; t; x ] ->
           let decl d =
             let n = String.length d in
             { g_name = BigZ.of_string (String.sub d 0 1); g_static = d.[1] = 's';
               g_def = (match d.[2] with 'i' -> GInit (BigZ.of_string (String.sub d 3 (n - 3))) | 't' -> GTentative | _ -> GExtern) } in
           let p = List.map (fun u -> List.map decl (split ',' u)) (String.split_on_char '|' enc) in
           let ti = int_of_string t and xz = BigZ.of_string x in
           w "DF %s %s %s sep=%s merged=%s" id t x (pzo (resolve_sep p ti xz)) (pzo (lookup (merge p) (rename_ref p ti xz)))
         | "DE" :: id :: spec :: _ ->
           (* spec: dreq,dasg,nreq,nasg,oasg,cd *)
           (match split ',' spec with
            | [ dreq; dasg; nreq; nasg; oasg; cd ] ->
              let asg = function "none" -> None | "nothing" -> Some [] | _ -> Some [ z 1 ] in
              let req = function "none" -> [] | n -> [ Gt (int_of_string n) ] in
              let cs = { creqs = req dreq; cassigns = asg dasg; cd = cd = "1";
                         bhvs = [ { assumes = Lt 0; reqs = req nreq; special = true; assigns = asg nasg };
                                  { assumes = Ge 0; reqs = []; special = false; assigns = asg oasg } ] } in
              let c = to_ctr cs in
              let u = sf_up c and v = sf c in
              let dxs = List.map z [ -200; -50; -20; -5; -1; 0; 1; 5 ] in
              let vv f = String.concat "" (List.map (fun x -> b01 (f x)) dxs) in
              w "DE %s nreq=%d asg=%s nb=%d pre=%s alw=%s vpre=%s valw=%s" id (List.length u.c_requires) (passg u.c_assigns)
                (List.length u.c_bhvs) (vv (sf_pre u)) (vv (fun x -> sf_allowed u x (z 1)))
                (vv (sf_pre v)) (vv (fun x -> sf_allowed v x (z 1)))
            | _ -> w "DE %s bad" id)
         | _ -> ()
       done
     with End_of_file -> ());
    close_in ic;
    close_out oc

let () =
  part_e_types ();
  part_e_lower ();
  part_e_unroll ();
  part_e_annot ();
  part_e_dispatch ();
  part_e_inline ();
  part_e_sf ();
  part_e_collapse ();
  part_e_oneret ();
  part_e_merge ();
  part_d ();
  let names = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) counts []) in
  List.iter (fun k -> emit "OPS %s %d" k (Hashtbl.find counts k)) names;
  close_out out_e;
  Printf.printf "[diff-E] %d operations exercised\n" (List.length names)
