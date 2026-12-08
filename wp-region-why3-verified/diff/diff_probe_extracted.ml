(* Part E: native harness over the extracted Wp_region_why3_core_rocq.
   1. Oracle replay: every line of the Part A C99 oracle through the
      matching api_* operation (0 disagreements required).
   2. Model witnesses of the 16 live defects (#282-#297): the upstream model
      gives the wrong answer, the verified operation the right one. #284,
      #285, #288, #294, #295 and #297 have no dedicated _upstream operation:
      they are encoded through api_may_alias / api_exec_target (entry
      bindings dropped, field-path cells instead of byte cells, fresh summary
      vertex); #296 transcribes incl_upstream / incl_fixed of
      NegativeWitnesses.v (no extracted counterpart). The encoding of each
      witness is reported in witness_encodings.
   3. Seeded sweeps (DIFF_SEED): region graphs vs reachability, memories vs a
      naive memcpy, programs for api_may_alias vs api_exec_target, byte
      ranges, codec, bit operations, crash models. Every sweep takes the
      operation under test as a parameter.
   4. Mutants of the verified operations, run through the same sweeps; each
      must be caught.
   5. Coverage: calls per exported api_* operation (36 expected).
   Writes JSON to $DIFF_EXTRACTED_OUT. *)

module BigZ = Z
module W = Wp_region_why3_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42
let oracle_file = try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> "c99_gcc_O2.txt"
let out_file = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json"
let failures : string list ref = ref []
let fail msg = if List.length !failures < 40 then failures := msg :: !failures

(* ------------------------------------------------------------------------ *)
(* Counted wrappers of the 36 exported operations                           *)
(* ------------------------------------------------------------------------ *)

let api_names =
  [ "api_to_uint"; "api_to_sint"; "api_cdiv"; "api_cmod"; "api_land"; "api_lor"; "api_lxor"; "api_lnot";
    "api_lsl"; "api_lsr"; "api_bit_test"; "api_separated"; "api_included"; "api_sep_memval_upstream";
    "api_valid_rw"; "api_decode"; "api_encode"; "api_decode_be"; "api_memcpy_read"; "api_memcpy_read_upstream";
    "api_vrepeat"; "api_vnth"; "api_region_included"; "api_region_included_upstream"; "api_region_separated";
    "api_region_separated_upstream"; "api_exec_target"; "api_may_alias"; "api_may_alias_upstream"; "api_check";
    "api_region_node"; "api_region_node_upstream"; "api_obj_path"; "api_obj_path_upstream"; "api_bind_targets";
    "api_bind_targets_upstream" ]

let calls : (string, int) Hashtbl.t = Hashtbl.create 64
let tick n = Hashtbl.replace calls n (1 + try Hashtbl.find calls n with Not_found -> 0)
let to_uint w x = tick "api_to_uint"; W.api_to_uint w x
let to_sint w x = tick "api_to_sint"; W.api_to_sint w x
let cdiv a b = tick "api_cdiv"; W.api_cdiv a b
let cmod a b = tick "api_cmod"; W.api_cmod a b
let land_ a b = tick "api_land"; W.api_land a b
let lor_ a b = tick "api_lor"; W.api_lor a b
let lxor_ a b = tick "api_lxor"; W.api_lxor a b
let lnot_ a = tick "api_lnot"; W.api_lnot a
let lsl_ a n = tick "api_lsl"; W.api_lsl a n
let lsr_ a n = tick "api_lsr"; W.api_lsr a n
let bit_test a k = tick "api_bit_test"; W.api_bit_test a k
let separated b1 o1 l1 b2 o2 l2 = tick "api_separated"; W.api_separated b1 o1 l1 b2 o2 l2
let included b1 o1 l1 b2 o2 l2 = tick "api_included"; W.api_included b1 o1 l1 b2 o2 l2
let sep_memval_upstream b1 o1 l1 b2 o2 l2 =
  tick "api_sep_memval_upstream"; W.api_sep_memval_upstream b1 o1 l1 b2 o2 l2
let valid_rw s b o n = tick "api_valid_rw"; W.api_valid_rw s b o n
let decode l = tick "api_decode"; W.api_decode l
let encode n v = tick "api_encode"; W.api_encode n v
let decode_be l = tick "api_decode_be"; W.api_decode_be l
let memcpy_read mt ms tb to_ sb so size b o = tick "api_memcpy_read"; W.api_memcpy_read mt ms tb to_ sb so size b o
let memcpy_read_upstream mt ms tb to_ sb so size b o =
  tick "api_memcpy_read_upstream"; W.api_memcpy_read_upstream mt ms tb to_ sb so size b o
let vrepeat l n = tick "api_vrepeat"; W.api_vrepeat l n
let vnth l n = tick "api_vnth"; W.api_vnth l n
let region_included g s t = tick "api_region_included"; W.api_region_included g s t
let region_included_upstream g s t = tick "api_region_included_upstream"; W.api_region_included_upstream g s t
let region_separated g s t = tick "api_region_separated"; W.api_region_separated g s t
let region_separated_upstream g s t = tick "api_region_separated_upstream"; W.api_region_separated_upstream g s t
let exec_target p c = tick "api_exec_target"; W.api_exec_target p c
let may_alias n p a b = tick "api_may_alias"; W.api_may_alias n p a b
let may_alias_upstream n p a b = tick "api_may_alias_upstream"; W.api_may_alias_upstream n p a b
let check n p = tick "api_check"; W.api_check n p
let region_node i = tick "api_region_node"; W.api_region_node i
let region_node_upstream i = tick "api_region_node_upstream"; W.api_region_node_upstream i
let obj_path o p = tick "api_obj_path"; W.api_obj_path o p
let obj_path_upstream o p = tick "api_obj_path_upstream"; W.api_obj_path_upstream o p
let bind_targets n a = tick "api_bind_targets"; W.api_bind_targets n a
let bind_targets_upstream n a = tick "api_bind_targets_upstream"; W.api_bind_targets_upstream n a

(* ------------------------------------------------------------------------ *)
(* 1. Oracle replay                                                         *)
(* ------------------------------------------------------------------------ *)

let pow2 w = BigZ.shift_left BigZ.one w
let t_init i = z ((i * 7 + 3) land 0xFF)
let s_init i = z ((i * 13 + 200) land 0xFF)
let mt_oracle = List.init 16 (fun i -> ((z 1, z i), t_init i))
let ms_oracle = List.init 16 (fun i -> ((z 2, z i), s_init i))

type codec = { enc : int -> BigZ.t -> BigZ.t list; dec : BigZ.t list -> BigZ.t }

let real_codec = { enc = encode; dec = decode }
let real_div = (cdiv, cmod)

(* Returns (lines, disagreements, upstream memcpy mismatches). *)
let replay ?(quiet = false) ?(codec = real_codec) ?(div = real_div) ?(memcpy = memcpy_read) ?(sep = separated) lines =
  let dis = ref 0 and up = ref 0 and n = ref 0 in
  let bad l = incr dis; if not quiet then fail ("oracle: " ^ l) in
  let zl = List.map zs in
  List.iter
    (fun l ->
      incr n;
      let ok =
        match String.split_on_char ' ' l with
        | [ "DIV"; a; b; q; r ] ->
            let a = zs a and b = zs b in
            BigZ.equal ((fst div) a b) (zs q) && BigZ.equal ((snd div) a b) (zs r)
        | [ "CONV"; w; "u"; x; v ] -> BigZ.equal (to_uint (zs w) (zs x)) (zs v)
        | [ "CONV"; w; "s"; x; v ] -> BigZ.equal (to_sint (zs w) (zs x)) (zs v)
        | [ "SHL"; w; x; k; v ] -> BigZ.equal (to_uint (zs w) (lsl_ (zs x) (zs k))) (zs v)
        | [ "SHR"; _; x; k; v ] -> BigZ.equal (lsr_ (zs x) (zs k)) (zs v)
        | [ "BIT"; x; k; b ] -> bit_test (zs x) (zs k) = (b = "1")
        | [ "AND"; w; x; y; v ] -> BigZ.equal (to_uint (zs w) (land_ (zs x) (zs y))) (zs v)
        | [ "OR"; w; x; y; v ] -> BigZ.equal (to_uint (zs w) (lor_ (zs x) (zs y))) (zs v)
        | [ "XOR"; w; x; y; v ] -> BigZ.equal (to_uint (zs w) (lxor_ (zs x) (zs y))) (zs v)
        | [ "NOT"; w; x; v ] -> BigZ.equal (to_uint (zs w) (lnot_ (zs x))) (zs v)
        | [ "ANDS"; x; y; v ] -> BigZ.equal (land_ (zs x) (zs y)) (zs v)
        | [ "ORS"; x; y; v ] -> BigZ.equal (lor_ (zs x) (zs y)) (zs v)
        | [ "XORS"; x; y; v ] -> BigZ.equal (lxor_ (zs x) (zs y)) (zs v)
        | [ "NOTS"; x; v ] -> BigZ.equal (lnot_ (zs x)) (zs v)
        | "ENC" :: w :: v :: bytes ->
            let bytes = zl bytes and v = zs v in
            let e = codec.enc (int_of_string w / 8) v in
            List.equal BigZ.equal e bytes && BigZ.equal (codec.dec bytes) v
            && BigZ.equal (decode_be (List.rev bytes)) v
        | [ "DEC"; w; v ] -> BigZ.equal (codec.dec (codec.enc (int_of_string w / 8) (zs v))) (zs v)
        | [ "SEP"; same; o1; l1; o2; l2; s; i ] ->
            let b2 = if same = "1" then z 1 else z 2 in
            let a = (z 1, zs o1, zs l1, b2, zs o2, zs l2) in
            let (b1, o1, l1, b2, o2, l2) = a in
            sep b1 o1 l1 b2 o2 l2 = (s = "1") && included b1 o1 l1 b2 o2 l2 = (i = "1")
        | [ "VALID"; size; o; k; v ] -> valid_rw [ (z 1, zs size) ] (z 1) (zs o) (zs k) = (v = "1")
        | "MCPY" :: to_ :: so :: size :: res ->
            let res = zl res in
            let ok = ref true in
            List.iteri
              (fun i r ->
                let f m = m mt_oracle ms_oracle (z 1) (zs to_) (z 2) (zs so) (zs size) (z 1) (z i) in
                if not (BigZ.equal (f memcpy) r) then ok := false;
                if not (BigZ.equal (f memcpy_read_upstream) r) then incr up)
              res;
            !ok
        | "VREP" :: n :: k :: rest ->
            let k = int_of_string k in
            let pat = zl (List.filteri (fun i _ -> i < k) rest) in
            let res = zl (List.filteri (fun i _ -> i > k) rest) in
            let r = vrepeat pat (zs n) in
            List.equal BigZ.equal r res
            && List.for_all (fun i -> BigZ.equal (vnth r (z i)) (List.nth res i)) (List.init (List.length res) Fun.id)
            && BigZ.equal (vnth r (z (List.length res))) BigZ.zero
        | _ -> false
      in
      if not ok then bad l)
    lines;
  (!n, !dis, !up)

let read_lines f =
  let ic = open_in f in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; List.rev acc in
  go []

(* ------------------------------------------------------------------------ *)
(* Sweep bookkeeping                                                        *)
(* ------------------------------------------------------------------------ *)

type stat = { mutable checks : int; mutable applied : int; mutable skipped : int; mutable refuted : int }

let sweeps : (string * stat) list ref = ref []
let new_stat () = { checks = 0; applied = 0; skipped = 0; refuted = 0 }
let record name st = sweeps := (name, st) :: !sweeps

(* ------------------------------------------------------------------------ *)
(* Random generators                                                        *)
(* ------------------------------------------------------------------------ *)

(* Well-formed region graph: every parent strictly shallower (rg_wf). *)
let gen_graph () =
  let n = 2 + Random.int 7 in
  let depth = Array.init n (fun i -> if i = 0 then 0 else Random.int 4) in
  List.init n (fun i ->
      let cands = List.filter (fun j -> depth.(j) < depth.(i)) (List.init n Fun.id) in
      let parents = List.filter (fun _ -> Random.int 3 = 0) cands in
      let parents = if parents = [] && cands <> [] && Random.bool () then [ List.hd cands ] else parents in
      (i, (parents, depth.(i))))

let reach g s t =
  let parents n = match List.assoc_opt n g with Some (p, _) -> p | None -> [] in
  let rec go seen = function
    | [] -> false
    | n :: tl -> n = t || (if List.mem n seen then go seen tl else go (n :: seen) (parents n @ tl))
  in
  go [] [ s ]

let gen_mem bases =
  let keys = List.concat_map (fun b -> List.init 16 (fun o -> (z b, z (o - 2)))) bases in
  List.filter_map (fun k -> if Random.int 4 = 0 then None else Some (k, z (Random.int 256))) keys

let mem_ref m (b, o) =
  match List.find_opt (fun ((b', o'), _) -> BigZ.equal b b' && BigZ.equal o o') m with
  | Some (_, v) -> v
  | None -> BigZ.zero

(* Random programs over [nc] cells. *)
let gen_expr nc =
  let c () = Random.int nc in
  match Random.int 7 with
  | 0 | 1 -> W.EAddr (c ())
  | 2 | 3 -> W.ERead (c ())
  | 4 -> W.EDeref (c ())
  | 5 -> W.ERoundTrip (if Random.bool () then W.EAddr (c ()) else W.ERead (c ()))
  | _ -> W.EInt (z (Random.int 9))

let gen_prog nc len =
  List.init len (fun _ ->
      match Random.int 6 with
      | 0 | 1 | 2 -> W.SAssign (Random.int nc, gen_expr nc)
      | 3 -> W.SStore (Random.int nc, gen_expr nc)
      | _ ->
          let k = 1 + Random.int 2 in
          W.SCopy (List.init k (fun _ -> Random.int nc), List.init k (fun _ -> Random.int nc)))

let progs =
  lazy
    (Random.init (seed + 3);
     List.init 300 (fun _ ->
         let nc = 3 + Random.int 4 in
         (nc, gen_prog nc (2 + Random.int 7))))

(* ------------------------------------------------------------------------ *)
(* 3. Sweeps (parameterised by the operation under test)                    *)
(* ------------------------------------------------------------------------ *)

let graphs = lazy (Random.init (seed + 1); List.init 400 (fun _ -> gen_graph ()))

(* included g s t must equal reach g s t. *)
let sweep_region_included incl =
  let st = new_stat () in
  List.iter
    (fun g ->
      let n = List.length g in
      for s = 0 to n - 1 do
        for t = 0 to n - 1 do
          st.checks <- st.checks + 1;
          st.applied <- st.applied + 1;
          if incl g s t <> reach g s t then st.refuted <- st.refuted + 1
        done
      done)
    (Lazy.force graphs);
  st

(* separated g s t = true must imply neither node reaches the other. *)
let sweep_region_separated sep =
  let st = new_stat () in
  List.iter
    (fun g ->
      let n = List.length g in
      for s = 0 to n - 1 do
        for t = 0 to n - 1 do
          st.checks <- st.checks + 1;
          if sep g s t then begin
            st.applied <- st.applied + 1;
            if reach g s t || reach g t s then st.refuted <- st.refuted + 1
          end
          else st.skipped <- st.skipped + 1
        done
      done)
    (Lazy.force graphs);
  st

let memcpy_cases =
  lazy
    (Random.init (seed + 2);
     List.init 400 (fun _ ->
         let mt = gen_mem [ 1; 2; 3 ] and ms = gen_mem [ 1; 2; 3 ] in
         let tb = z (1 + Random.int 3) and sb = z (1 + Random.int 3) in
         let to_ = z (Random.int 8) and so = z (Random.int 8) and size = z (Random.int 7) in
         let reads = List.init 12 (fun _ -> (z (1 + Random.int 3), z (Random.int 18 - 2))) in
         (mt, ms, tb, to_, sb, so, size, reads)))

let sweep_memcpy mc =
  let st = new_stat () in
  List.iter
    (fun (mt, ms, tb, to_, sb, so, size, reads) ->
      List.iter
        (fun (b, o) ->
          st.checks <- st.checks + 1;
          st.applied <- st.applied + 1;
          let expect =
            if BigZ.equal b tb && BigZ.leq to_ o && BigZ.lt o (BigZ.add to_ size) then
              mem_ref ms (sb, BigZ.add so (BigZ.sub o to_))
            else mem_ref mt (b, o)
          in
          if not (BigZ.equal (mc mt ms tb to_ sb so size b o) expect) then st.refuted <- st.refuted + 1)
        reads)
    (Lazy.force memcpy_cases);
  st

(* may_alias = Some false must never hold for two cells with the same run-time target. *)
let sweep_may_alias ma =
  let st = new_stat () in
  List.iter
    (fun (nc, p) ->
      for a = 0 to nc - 1 do
        for b = a + 1 to nc - 1 do
          st.checks <- st.checks + 1;
          match ma nc p a b with
          | None -> st.skipped <- st.skipped + 1
          | Some ans ->
              st.applied <- st.applied + 1;
              let ta = exec_target p a and tb = exec_target p b in
              if (not ans) && ta <> None && ta = tb then st.refuted <- st.refuted + 1
        done
      done)
    (Lazy.force progs);
  st

let sweep_check () =
  let st = new_stat () in
  List.iter
    (fun (nc, p) ->
      st.checks <- st.checks + 1;
      st.applied <- st.applied + 1;
      if not (check nc p) then st.refuted <- st.refuted + 1)
    (Lazy.force progs);
  st

(* Byte-level reference of separated / included. *)
let ranges =
  lazy
    (Random.init (seed + 4);
     List.init 400 (fun _ ->
         let b1 = 1 + Random.int 2 and b2 = 1 + Random.int 2 in
         (b1, Random.int 10 - 2, Random.int 6 - 1, b2, Random.int 10 - 2, Random.int 6 - 1)))

let bytes_of b o l = List.init (max l 0) (fun i -> (b, o + i))

let sweep_bytes name op reference =
  let st = new_stat () in
  List.iter
    (fun (b1, o1, l1, b2, o2, l2) ->
      st.checks <- st.checks + 1;
      st.applied <- st.applied + 1;
      let r = reference (bytes_of b1 o1 l1) (bytes_of b2 o2 l2) in
      if op (z b1) (z o1) (z l1) (z b2) (z o2) (z l2) <> r then st.refuted <- st.refuted + 1)
    (Lazy.force ranges);
  ignore name;
  st

let sep_ref r1 r2 = not (List.exists (fun x -> List.mem x r2) r1)
let incl_ref r1 r2 = List.for_all (fun x -> List.mem x r2) r1

(* sep_memval_upstream is MemVal's separated: compare on positive lengths. *)
let sweep_sep_memval op =
  let st = new_stat () in
  List.iter
    (fun (b1, o1, l1, b2, o2, l2) ->
      st.checks <- st.checks + 1;
      if l1 > 0 && l2 > 0 then begin
        st.applied <- st.applied + 1;
        if op (z b1) (z o1) (z l1) (z b2) (z o2) (z l2) <> sep_ref (bytes_of b1 o1 l1) (bytes_of b2 o2 l2) then
          st.refuted <- st.refuted + 1
      end
      else st.skipped <- st.skipped + 1)
    (Lazy.force ranges);
  st

let sweep_valid () =
  Random.init (seed + 5);
  let st = new_stat () in
  for _ = 1 to 400 do
    let sizes = [ (z 1, z (Random.int 9)); (z 2, z (Random.int 9)) ] in
    let b = Random.int 3 and o = Random.int 12 - 2 and n = Random.int 6 - 1 in
    let size = match List.assoc_opt (z b) sizes with Some s -> BigZ.to_int s | None -> 0 in
    let expect = n <= 0 || (b > 0 && o >= 0 && o + n <= size) in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if valid_rw sizes (z b) (z o) (z n) <> expect then st.refuted <- st.refuted + 1
  done;
  st

let sweep_codec c =
  Random.init (seed + 6);
  let st = new_stat () in
  for _ = 1 to 400 do
    let n = Random.int 9 in
    let v = BigZ.of_int64 (Random.int64 Int64.max_int) in
    let v = BigZ.erem v (pow2 (8 * n)) in
    let bytes = c.enc n v in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    let le_ref = List.init n (fun i -> BigZ.erem (BigZ.shift_right v (8 * i)) (z 256)) in
    if not (List.equal BigZ.equal bytes le_ref && BigZ.equal (c.dec bytes) v && BigZ.equal (decode_be (List.rev bytes)) v)
    then st.refuted <- st.refuted + 1
  done;
  st

let rand_z () =
  let v = BigZ.of_int64 (Random.int64 Int64.max_int) in
  let v = BigZ.shift_right v (Random.int 63) in
  if Random.bool () then BigZ.neg v else v

let sweep_int ?(div = real_div) () =
  Random.init (seed + 7);
  let st = new_stat () in
  for _ = 1 to 400 do
    let a = rand_z () and b = rand_z () and k = Random.int 70 in
    let w = List.nth [ 8; 16; 32; 64 ] (Random.int 4) in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    let m = pow2 w and h = pow2 (w - 1) in
    let ok =
      BigZ.equal (to_uint (z w) a) (BigZ.erem a m)
      && BigZ.equal (to_sint (z w) a) (let r = BigZ.erem a m in if BigZ.geq r h then BigZ.sub r m else r)
      && (BigZ.equal b BigZ.zero
         || (BigZ.equal ((fst div) a b) (BigZ.div a b) && BigZ.equal ((snd div) a b) (BigZ.rem a b)))
      && BigZ.equal (land_ a b) (BigZ.logand a b)
      && BigZ.equal (lor_ a b) (BigZ.logor a b)
      && BigZ.equal (lxor_ a b) (BigZ.logxor a b)
      && BigZ.equal (lnot_ a) (BigZ.lognot a)
      && BigZ.equal (lsl_ a (z k)) (BigZ.shift_left a k)
      && BigZ.equal (lsr_ a (z k)) (BigZ.shift_right a k)
      && bit_test a (z k) = BigZ.testbit a k
    in
    if not ok then st.refuted <- st.refuted + 1
  done;
  st

let sweep_vlist () =
  Random.init (seed + 8);
  let st = new_stat () in
  for _ = 1 to 400 do
    let pat = List.init (Random.int 4) (fun _ -> z (Random.int 50)) and n = Random.int 5 - 1 in
    let r = vrepeat pat (z n) in
    let expect = List.concat (List.init (max n 0) (fun _ -> pat)) in
    (* indices are naturals in vlist: negative indices are outside the theory *)
    let i = Random.int 14 in
    let nth = if i >= 0 && i < List.length expect then List.nth expect i else BigZ.zero in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if not (List.equal BigZ.equal r expect && BigZ.equal (vnth r (z i)) nth) then st.refuted <- st.refuted + 1
  done;
  st

(* Crash models: totality on every input / every well-typed path / every valid call. *)
let sweep_region_node op =
  Random.init (seed + 9);
  let st = new_stat () in
  for _ = 1 to 400 do
    let i =
      match Random.int 4 with
      | 0 -> W.RIntToPtr
      | 1 -> W.RField (z (Random.int 8), z (Random.int 6 - 1))
      | 2 -> W.RIncompleteArray
      | _ -> W.RPlain
    in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op i = None then st.refuted <- st.refuted + 1
  done;
  st

let rec gen_obj d =
  if d = 0 then W.OInt
  else match Random.int 3 with 0 -> W.OInt | 1 -> W.OArray (gen_obj (d - 1)) | _ -> W.OPtr (gen_obj (d - 1))

(* A random well-typed path: S only on pointers, I anywhere (pointer arithmetic). *)
let rec gen_path o d =
  if d = 0 then []
  else
    match o with
    | W.OPtr t when Random.bool () -> W.RS :: gen_path t (d - 1)
    | W.OArray t when Random.bool () -> W.RI :: gen_path t (d - 1)
    | _ -> if Random.int 3 = 0 then [] else W.RI :: gen_path o (d - 1)

let sweep_obj_path op =
  Random.init (seed + 10);
  let st = new_stat () in
  for _ = 1 to 400 do
    let o = gen_obj 3 in
    let p = gen_path o 4 in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op o p = None then st.refuted <- st.refuted + 1
  done;
  st

let sweep_bind op =
  Random.init (seed + 11);
  let st = new_stat () in
  for _ = 1 to 400 do
    let ar = List.init (1 + Random.int 4) (fun _ -> Random.int 4) in
    let n = List.nth ar (Random.int (List.length ar)) in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    match op n ar with
    | Some l when List.mem n l && List.for_all (( = ) n) l -> ()
    | _ -> st.refuted <- st.refuted + 1
  done;
  st

(* ------------------------------------------------------------------------ *)
(* 2. Model witnesses of the live defects                                   *)
(* ------------------------------------------------------------------------ *)

let witnesses : (string * bool) list ref = ref []
let encodings : (string * string) list ref = ref []

let witness id enc ok =
  witnesses := (id, ok) :: !witnesses;
  encodings := (id, enc) :: !encodings;
  if not ok then fail ("model witness failed: " ^ id)

let same_target p a b =
  match (exec_target p a, exec_target p b) with Some x, Some y -> x = y | _ -> false

let do_witnesses () =
  (* #282: assigns t[2..3]: target and source at offset 2, size 2. *)
  let ms = List.init 4 (fun i -> ((z 1, z i), z 7)) in
  witness "bug_membytes_memcpy_length" "api_memcpy_read vs api_memcpy_read_upstream"
    (BigZ.equal (memcpy_read [] ms (z 1) (z 2) (z 1) (z 2) (z 2) (z 1) (z 2)) (z 7)
    && BigZ.equal (memcpy_read_upstream [] ms (z 1) (z 2) (z 1) (z 2) (z 2) (z 1) (z 2)) BigZ.zero);
  (* #283: g_field: node 1 (s.a, depth 1) has parent 0 (s). *)
  let g = [ (1, ([ 0 ], 1)); (0, ([], 0)) ] in
  witness "bug_region_field_included" "api_region_separated vs api_region_separated_upstream on g_field"
    (region_separated_upstream g 1 0 && (not (region_separated g 1 0)) && region_included g 1 0
    && not (region_included_upstream g 1 0));
  (* #284: f(&x,&x): p = 0, q = 1, x = 2; upstream drops the entry bindings. *)
  let inits = [ W.SAssign (0, W.EAddr 2); W.SAssign (1, W.EAddr 2) ] in
  let body = [ W.SStore (0, W.EInt (z 1)); W.SStore (1, W.EInt (z 2)) ] in
  witness "bug_region_formals_separated" "api_may_alias with entry bindings vs body only (bindings dropped)"
    (same_target (inits @ body) 0 1
    && may_alias 3 (inits @ body) 0 1 = Some true
    && may_alias 3 body 0 1 = Some false);
  (* #285: int *g = &x: g = 0, x = 1, witness pointer y = &x is cell 2. *)
  let inits = [ W.SAssign (0, W.EAddr 1) ] in
  let body = [ W.SAssign (1, W.EInt (z 0)); W.SStore (0, W.EInt (z 1)); W.SAssign (2, W.EAddr 1) ] in
  witness "bug_region_global_init" "api_may_alias with the global initializer vs without"
    (same_target (inits @ body) 0 2
    && may_alias 3 (inits @ body) 0 2 = Some true
    && may_alias 3 body 0 2 = Some false);
  (* #286: a = (uintptr_t)&x; q = (int * )a; r = &x. *)
  let p = [ W.SAssign (1, W.ERoundTrip (W.EAddr 0)); W.SAssign (2, W.ERoundTrip (W.ERead 1)); W.SAssign (3, W.EAddr 0) ] in
  witness "bug_region_uintptr_roundtrip" "api_may_alias vs api_may_alias_upstream (round trip dropped)"
    (same_target p 2 3 && may_alias 4 p 2 3 = Some true && may_alias_upstream 4 p 2 3 = Some false);
  (* #287: a = &x; b = &y; byte copy of a into b. *)
  let p = [ W.SAssign (2, W.EAddr 0); W.SAssign (3, W.EAddr 1); W.SCopy ([ 3 ], [ 2 ]) ] in
  witness "bug_region_bytecopy_pointer" "api_may_alias vs api_may_alias_upstream (aggregate copy dropped)"
    (same_target p 3 2 && may_alias 4 p 3 2 = Some true && may_alias_upstream 4 p 3 2 = Some false);
  (* #288: init() assigns gp \from \nothing; implementation gp = &x; q = &x. *)
  let abs_fixed = [ W.SAssign (0, W.EAddr 1) ] and q = [ W.SAssign (2, W.EAddr 1) ] in
  witness "bug_wp_from_nothing" "api_may_alias with abs_fixed vs abs_upstream (empty call abstraction)"
    (same_target (abs_fixed @ q) 0 2
    && may_alias 3 (abs_fixed @ q) 0 2 = Some true
    && may_alias 3 q 0 2 = Some false);
  (* #289: two distinct bases are separated; MemVal answers not separated. *)
  witness "bug_memval_may_must" "api_separated vs api_sep_memval_upstream"
    (separated (z 1) (z 0) (z 4) (z 2) (z 0) (z 4) && not (sep_memval_upstream (z 1) (z 0) (z 4) (z 2) (z 0) (z 4)));
  (* #290 *)
  witness "bug_region_crashes" "api_region_node vs api_region_node_upstream"
    (List.for_all
       (fun i -> region_node_upstream i = None && region_node i <> None)
       [ W.RIntToPtr; W.RField (z 4, z 0); W.RIncompleteArray ]);
  (* #291: p[0] with int *p: path [S; I] on an int pointee. *)
  witness "bug_zeroalias_array_crash" "api_obj_path vs api_obj_path_upstream"
    (obj_path_upstream (W.OPtr W.OInt) [ W.RS; W.RI ] = None && obj_path (W.OPtr W.OInt) [ W.RS; W.RI ] = Some W.OInt);
  (* #292: targets of arity 1 and 2, call with 1 argument. *)
  witness "bug_alias_crashes" "api_bind_targets vs api_bind_targets_upstream"
    (bind_targets_upstream 1 [ 1; 2 ] = None && bind_targets 1 [ 1; 2 ] = Some [ 1 ]);
  (* #293: x = 0, s1.f = 1, s2.f = 2, r = 3: s1.f = &x; s2 = s1; r = s2.f. *)
  let p = [ W.SAssign (1, W.EAddr 0); W.SCopy ([ 2 ], [ 1 ]); W.SAssign (3, W.ERead 2) ] in
  witness "bug_alias_struct_copy" "api_may_alias vs api_may_alias_upstream (struct copy dropped)"
    (same_target p 1 3 && may_alias 4 p 1 3 = Some true && may_alias_upstream 4 p 1 3 = Some false);
  (* #294: union: u.p and u.q are one byte cell (1); the upstream vertex per
     field path gives u.q its own cell (4). x = 0, r = 2, y = &x is 3. *)
  let byte_cells = [ W.SAssign (1, W.EAddr 0); W.SAssign (2, W.ERead 1); W.SAssign (3, W.EAddr 0) ] in
  let field_cells = [ W.SAssign (1, W.EAddr 0); W.SAssign (2, W.ERead 4); W.SAssign (3, W.EAddr 0) ] in
  witness "bug_alias_union_fields" "api_may_alias on byte cells vs field-path cells (vertex_upstream)"
    (same_target byte_cells 2 3 && may_alias 5 byte_cells 2 3 = Some true && may_alias 5 field_cells 2 3 = Some false);
  (* #295: p = get() with get returning &g; q = &g. g = 0, p = 1, q = 2;
     the upstream summary instantiates the returned vertex freshly (cell 3). *)
  let fixed = [ W.SAssign (1, W.EAddr 0); W.SAssign (2, W.EAddr 0) ] in
  let upstream = [ W.SAssign (1, W.EAddr 3); W.SAssign (2, W.EAddr 0) ] in
  witness "bug_alias_global_summary" "api_may_alias with the caller vertex of g vs a fresh summary vertex"
    (same_target fixed 1 2 && may_alias 4 fixed 1 2 = Some true && may_alias 4 upstream 1 2 = Some false);
  (* #296: transcription of NegativeWitnesses.incl_upstream / incl_fixed. *)
  let depth_ok vars s s' d =
    List.for_all (fun v1 -> List.for_all (fun v2 -> s v1 d <> s v2 d || s' v1 d = s' v2 d) vars) vars
  in
  let incl_upstream vars _ s s' = depth_ok vars s s' 0 && depth_ok vars s s' 1 in
  let incl_fixed vars maxd s s' = List.for_all (depth_ok vars s s') (List.init (maxd + 1) Fun.id) in
  let s_body v d = if d = 2 then 7 else v and s_head v _ = v in
  witness "bug_alias_loop_fixpoint" "transcribed incl_upstream / incl_fixed (no extracted counterpart)"
    (incl_upstream [ 0; 1 ] 2 s_body s_head && not (incl_fixed [ 0; 1 ] 2 s_body s_head));
  (* #297: pi = (struct I * )&o; pi->g = &x; r = o.in.g; y = &x. x = 0,
     o.in.g = 1 (byte 0 of o), pi = 2, r = 3, y = 4; the upstream vertex of
     the path pi->g is a cell (5) distinct from o.in.g. *)
  let fm_bytes = [ W.SAssign (2, W.EAddr 1); W.SStore (2, W.EAddr 0); W.SAssign (3, W.ERead 1); W.SAssign (4, W.EAddr 0) ] in
  let fm_paths = [ W.SAssign (2, W.EAddr 5); W.SStore (2, W.EAddr 0); W.SAssign (3, W.ERead 1); W.SAssign (4, W.EAddr 0) ] in
  witness "bug_alias_first_member_cast" "api_may_alias on byte cells vs field-path cells (vertex_upstream), store through the cast pointer"
    (same_target fm_bytes 3 4 && may_alias 6 fm_bytes 3 4 = Some true && may_alias 6 fm_paths 3 4 = Some false)

(* ------------------------------------------------------------------------ *)
(* 4. Mutants                                                               *)
(* ------------------------------------------------------------------------ *)

let mutants : (string * bool) list ref = ref []

let mutant name caught =
  mutants := (name, caught) :: !mutants;
  if not caught then fail ("mutant survived: " ^ name)

let mk_mem l = W.mem_of_list l

let do_mutants oracle =
  let incl_with prune fuel g s t =
    let gr = W.graph_of_list g in
    W.incl_search prune gr (fuel (gr.W.depth s)) t s
  in
  mutant "region_prune_direction_flipped"
    ((sweep_region_included (incl_with (fun d dt -> d <= dt) (fun d -> d + 1))).refuted > 0);
  mutant "region_fuel_off_by_one" ((sweep_region_included (incl_with (fun d dt -> dt <= d) (fun d -> d))).refuted > 0);
  mutant "region_separated_one_sided"
    ((sweep_region_separated (fun g s t -> not (W.included_fixed (W.graph_of_list g) s t))).refuted > 0);
  let memcpy_end_index mt ms tb to_ sb so size b o =
    let m = mk_mem mt and src = mk_mem ms in
    let blk = W.bwrite_seq (m tb) to_ (W.to_seq (src sb) so (BigZ.add so (BigZ.pred size))) in
    W.mset m tb blk b o
  in
  mutant "memcpy_end_index_off_by_one" ((sweep_memcpy memcpy_end_index).refuted > 0);
  let sep_inclusive b1 o1 l1 b2 o2 l2 =
    BigZ.leq l1 BigZ.zero || BigZ.leq l2 BigZ.zero || not (BigZ.equal b1 b2)
    || BigZ.lt (BigZ.add o2 l2) o1 || BigZ.lt (BigZ.add o1 l1) o2
  in
  mutant "separated_inclusive_bound" ((sweep_bytes "separated" sep_inclusive sep_ref).refuted > 0);
  let rec has_rt = function W.ERoundTrip _ -> true | _ -> false in
  let drop_rt = List.filter (function W.SAssign (_, e) | W.SStore (_, e) -> not (has_rt e) | W.SCopy _ -> true) in
  let drop_copy = List.filter (function W.SCopy _ -> false | _ -> true) in
  mutant "round_trip_dropped" ((sweep_may_alias (fun n p a b -> W.api_may_alias n (drop_rt p) a b)).refuted > 0);
  mutant "struct_copy_dropped" ((sweep_may_alias (fun n p a b -> W.api_may_alias n (drop_copy p) a b)).refuted > 0);
  let be = { enc = (fun n v -> List.rev (W.api_encode n v)); dec = W.api_decode } in
  let _, dis_be, _ = replay ~quiet:true ~codec:be oracle in
  mutant "codec_byte_order" (dis_be > 0 && (sweep_codec be).refuted > 0);
  let floor_div = (BigZ.fdiv, (fun a b -> BigZ.sub a (BigZ.mul b (BigZ.fdiv a b)))) in
  let _, dis_div, _ = replay ~quiet:true ~div:floor_div oracle in
  mutant "cdiv_floor_rounding" (dis_div > 0 && (sweep_int ~div:floor_div ()).refuted > 0)

(* ------------------------------------------------------------------------ *)
(* Main                                                                     *)
(* ------------------------------------------------------------------------ *)

let () =
  let oracle = read_lines oracle_file in
  let n, dis, up = replay oracle in
  Printf.printf "[diff-E] oracle replay: %d lines, %d disagreements (upstream memcpy mismatches %d)\n" n dis up;
  if up = 0 then fail "oracle: api_memcpy_read_upstream never disagrees with the C99 memcpy";
  do_witnesses ();
  record "region_included" (sweep_region_included region_included);
  record "region_included_upstream" (sweep_region_included region_included_upstream);
  record "region_separated" (sweep_region_separated region_separated);
  record "region_separated_upstream" (sweep_region_separated region_separated_upstream);
  record "memcpy_read" (sweep_memcpy memcpy_read);
  record "memcpy_read_upstream" (sweep_memcpy memcpy_read_upstream);
  record "may_alias" (sweep_may_alias may_alias);
  record "may_alias_upstream" (sweep_may_alias may_alias_upstream);
  record "check" (sweep_check ());
  record "separated" (sweep_bytes "separated" separated sep_ref);
  record "included" (sweep_bytes "included" included incl_ref);
  record "sep_memval_upstream" (sweep_sep_memval sep_memval_upstream);
  record "valid_rw" (sweep_valid ());
  record "codec" (sweep_codec real_codec);
  record "int_bits" (sweep_int ());
  record "vlist" (sweep_vlist ());
  record "region_node" (sweep_region_node region_node);
  record "region_node_upstream" (sweep_region_node region_node_upstream);
  record "obj_path" (sweep_obj_path obj_path);
  record "obj_path_upstream" (sweep_obj_path obj_path_upstream);
  record "bind_targets" (sweep_bind bind_targets);
  record "bind_targets_upstream" (sweep_bind bind_targets_upstream);
  do_mutants oracle;
  List.iter
    (fun (nm, st) ->
      if String.ends_with ~suffix:"_upstream" nm then begin
        if st.refuted = 0 then fail ("upstream sweep never refuted: " ^ nm)
      end
      else if st.refuted > 0 then fail (Printf.sprintf "sweep %s refuted %d times" nm st.refuted))
    !sweeps;
  let sweeps = List.rev !sweeps and mutants = List.rev !mutants and wit = List.rev !witnesses in
  let caught = List.length (List.filter snd mutants) in
  let exercised = List.length (List.filter (fun n -> Hashtbl.mem calls n) api_names) in
  List.iter (fun n -> if not (Hashtbl.mem calls n) then fail ("api op never called: " ^ n)) api_names;
  let total_checks = List.fold_left (fun acc (_, st) -> acc + st.checks) 0 sweeps in
  let q s = "\"" ^ s ^ "\"" in
  let obj f l = "{" ^ String.concat "," (List.map f l) ^ "}" in
  let json =
    Printf.sprintf
      "{\"oracle_lines\":%d,\"oracle_disagreements\":%d,\"oracle_upstream_memcpy_mismatches\":%d,\"witnesses\":%s,\"witness_encodings\":%s,\"sweeps\":%s,\"sweep_checks\":%d,\"mutants\":%s,\"mutants_caught\":%d,\"mutants_total\":%d,\"api_calls\":%s,\"api_ops_exercised\":%d,\"api_ops_total\":%d,\"failures\":[%s]}\n"
      n dis up
      (obj (fun (k, v) -> Printf.sprintf "%s:%b" (q k) v) wit)
      (obj (fun (k, v) -> Printf.sprintf "%s:%s" (q k) (q v)) (List.rev !encodings))
      (obj
         (fun (k, st) ->
           Printf.sprintf "%s:{\"checks\":%d,\"applied\":%d,\"skipped\":%d,\"refuted\":%d}" (q k) st.checks st.applied
             st.skipped st.refuted)
         sweeps)
      total_checks
      (obj (fun (k, v) -> Printf.sprintf "%s:%b" (q k) v) mutants)
      caught (List.length mutants)
      (obj (fun k -> Printf.sprintf "%s:%d" (q k) (try Hashtbl.find calls k with Not_found -> 0)) api_names)
      exercised (List.length api_names)
      (String.concat "," (List.map (fun s -> q (String.escaped s)) (List.rev !failures)))
  in
  let oc = open_out out_file in
  output_string oc json;
  close_out oc;
  Printf.printf "[diff-E] witnesses %d/%d, sweep checks %d, mutants caught %d/%d, api ops %d/%d, failures %d\n"
    (List.length (List.filter snd wit)) (List.length wit) total_checks caught (List.length mutants) exercised
    (List.length api_names) (List.length !failures)
