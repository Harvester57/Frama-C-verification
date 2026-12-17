(* Part E: native harness over the extracted Wp_region_why3_core_rocq.
   1. Oracle replay: every line of the Part A C99 oracle through the
      matching api_* operation (0 disagreements required).
   2. Model witnesses of all 16 live defects (#282-#297) and every sub-defect
      of multi-part issues (#289, #290, #292): every single witness calls the
      extracted verified and _upstream api_* operations directly (zero
      hand-transcribed OCaml workarounds).
   3. Seeded sweeps (DIFF_SEED): region graphs vs reachability, memories vs a
      naive memcpy, programs for api_may_alias / api_region_may_alias /
      api_contract_may_alias vs api_exec_target (with non-vacuous precision
      checks), MemVal separated/range/init/valid_base, byte ranges, codec,
      bit operations, Alias lval-vertex / summary / loop-inclusion, and all
      crash models.
   4. 14 mutants of the verified operations, run through the same sweeps;
      each must be caught.
   5. Coverage: calls per exported api_* operation (55 expected).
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
(* Counted wrappers of the 55 exported operations                           *)
(* ------------------------------------------------------------------------ *)

let api_names =
  [ "api_to_uint"; "api_to_sint"; "api_cdiv"; "api_cmod"; "api_land"; "api_lor"; "api_lxor"; "api_lnot";
    "api_lsl"; "api_lsr"; "api_bit_test"; "api_separated"; "api_included"; "api_sep_memval_upstream";
    "api_sep_memval_range_upstream"; "api_memval_init"; "api_memval_init_upstream"; "api_memval_valid_base";
    "api_memval_valid_base_upstream"; "api_valid_rw"; "api_decode"; "api_encode"; "api_decode_be";
    "api_memcpy_read"; "api_memcpy_read_upstream"; "api_vrepeat"; "api_vnth"; "api_region_included";
    "api_region_included_upstream"; "api_region_separated"; "api_region_separated_upstream"; "api_exec_target";
    "api_may_alias"; "api_may_alias_upstream"; "api_region_may_alias"; "api_region_may_alias_upstream";
    "api_contract_may_alias"; "api_contract_may_alias_upstream"; "api_check"; "api_alias_lval_vertex";
    "api_alias_lval_vertex_upstream"; "api_alias_inst_summary"; "api_alias_inst_summary_upstream";
    "api_alias_incl"; "api_alias_incl_upstream"; "api_region_node"; "api_region_node_upstream";
    "api_obj_path"; "api_obj_path_upstream"; "api_bind_targets"; "api_bind_targets_upstream";
    "api_alias_fsucc"; "api_alias_fsucc_upstream"; "api_alias_lhost_mem"; "api_alias_lhost_mem_upstream" ]

let calls : (string, int) Hashtbl.t = Hashtbl.create 96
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
let sep_memval_range_upstream b1 o1 l1 b2 o2 l2 =
  tick "api_sep_memval_range_upstream"; W.api_sep_memval_range_upstream b1 o1 l1 b2 o2 l2
let memval_init inited b o = tick "api_memval_init"; W.api_memval_init inited b o
let memval_init_upstream inited b o = tick "api_memval_init_upstream"; W.api_memval_init_upstream inited b o
let memval_valid_base v ofs len = tick "api_memval_valid_base"; W.api_memval_valid_base v ofs len
let memval_valid_base_upstream v ofs len =
  tick "api_memval_valid_base_upstream"; W.api_memval_valid_base_upstream v ofs len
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
let region_may_alias n inits body a b = tick "api_region_may_alias"; W.api_region_may_alias n inits body a b
let region_may_alias_upstream n inits body a b =
  tick "api_region_may_alias_upstream"; W.api_region_may_alias_upstream n inits body a b
let contract_may_alias n c taken body a b =
  tick "api_contract_may_alias"; W.api_contract_may_alias n c taken body a b
let contract_may_alias_upstream n c taken body a b =
  tick "api_contract_may_alias_upstream"; W.api_contract_may_alias_upstream n c taken body a b
let check n p = tick "api_check"; W.api_check n p
let alias_lval_vertex tys lv = tick "api_alias_lval_vertex"; W.api_alias_lval_vertex tys lv
let alias_lval_vertex_upstream tys lv =
  tick "api_alias_lval_vertex_upstream"; W.api_alias_lval_vertex_upstream tys lv
let alias_inst_summary gs sv cv v = tick "api_alias_inst_summary"; W.api_alias_inst_summary gs sv cv v
let alias_inst_summary_upstream gs sv cv v =
  tick "api_alias_inst_summary_upstream"; W.api_alias_inst_summary_upstream gs sv cv v
let alias_incl s s' = tick "api_alias_incl"; W.api_alias_incl s s'
let alias_incl_upstream vars maxd s s' = tick "api_alias_incl_upstream"; W.api_alias_incl_upstream vars maxd s s'
let region_node i = tick "api_region_node"; W.api_region_node i
let region_node_upstream i = tick "api_region_node_upstream"; W.api_region_node_upstream i
let obj_path o p = tick "api_obj_path"; W.api_obj_path o p
let obj_path_upstream o p = tick "api_obj_path_upstream"; W.api_obj_path_upstream o p
let bind_targets n a = tick "api_bind_targets"; W.api_bind_targets n a
let bind_targets_upstream n a = tick "api_bind_targets_upstream"; W.api_bind_targets_upstream n a
let alias_fsucc edges f = tick "api_alias_fsucc"; W.api_alias_fsucc edges f
let alias_fsucc_upstream edges f = tick "api_alias_fsucc_upstream"; W.api_alias_fsucc_upstream edges f
let alias_lhost_mem fb e = tick "api_alias_lhost_mem"; W.api_alias_lhost_mem fb e
let alias_lhost_mem_upstream fb e = tick "api_alias_lhost_mem_upstream"; W.api_alias_lhost_mem_upstream fb e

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
            sep (z 1) (zs o1) (zs l1) b2 (zs o2) (zs l2) = (s = "1")
            && included (z 1) (zs o1) (zs l1) b2 (zs o2) (zs l2) = (i = "1")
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

(* Random programs over [nc] cells, including SCopy and SByteCopy. *)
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
      match Random.int 7 with
      | 0 | 1 | 2 -> W.SAssign (Random.int nc, gen_expr nc)
      | 3 -> W.SStore (Random.int nc, gen_expr nc)
      | 4 | 5 ->
          let k = 1 + Random.int 2 in
          W.SCopy (List.init k (fun _ -> Random.int nc), List.init k (fun _ -> Random.int nc))
      | _ -> W.SByteCopy (Random.int nc, Random.int nc))

let progs =
  lazy
    (Random.init (seed + 3);
     List.init 300 (fun _ ->
         let nc = 3 + Random.int 4 in
         (nc, gen_prog nc (2 + Random.int 7))))

let region_progs =
  lazy
    (Random.init (seed + 12);
     List.init 250 (fun _ ->
         let nc = 4 + Random.int 3 in
         let inits = List.init (1 + Random.int 3) (fun _ -> (Random.int nc, W.EAddr (Random.int nc))) in
         let body = gen_prog nc (2 + Random.int 6) in
         (nc, inits, body)))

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

(* may_alias = Some false must never hold for two cells with the same run-time
   target, AND must return Some false on at least one non-aliased pair (non-vacuity). *)
let sweep_may_alias ?(check_precision = false) ma =
  let st = new_stat () in
  let separated_pairs = ref 0 in
  List.iter
    (fun (nc, p) ->
      for a = 0 to nc - 1 do
        for b = a + 1 to nc - 1 do
          st.checks <- st.checks + 1;
          match ma nc p a b with
          | None -> st.skipped <- st.skipped + 1
          | Some ans ->
              st.applied <- st.applied + 1;
              if not ans then incr separated_pairs;
              let ta = exec_target p a and tb = exec_target p b in
              if (not ans) && ta <> None && ta = tb then st.refuted <- st.refuted + 1
        done
      done)
    (Lazy.force progs);
  if check_precision && !separated_pairs = 0 then fail "sweep_may_alias vacuous: never returned Some false";
  st

let sweep_region_may_alias rma =
  let st = new_stat () in
  List.iter
    (fun (nc, inits, body) ->
      let full = List.map (fun (c, e) -> W.SAssign (c, e)) inits @ body in
      for a = 0 to nc - 1 do
        for b = a + 1 to nc - 1 do
          st.checks <- st.checks + 1;
          match rma nc inits body a b with
          | None -> st.skipped <- st.skipped + 1
          | Some ans ->
              st.applied <- st.applied + 1;
              let ta = exec_target full a and tb = exec_target full b in
              if (not ans) && ta <> None && ta = tb then st.refuted <- st.refuted + 1
        done
      done)
    (Lazy.force region_progs);
  st

let contract_cases =
  lazy
    (Random.init (seed + 13);
     List.init 250 (fun _ ->
         let nc = 4 in
         let assigned = 0 in
         let taken = [ 1; 2 ] in
         let d = List.nth taken (Random.int (List.length taken)) in
         let body = [ W.SAssign (3, W.EAddr d) ] in
         (nc, assigned, taken, d, body)))

let sweep_contract_may_alias cma =
  let st = new_stat () in
  List.iter
    (fun (nc, assigned, taken, d, body) ->
      let full = W.SAssign (assigned, W.EAddr d) :: body in
      st.checks <- st.checks + 1;
      match cma nc assigned taken body assigned 3 with
      | None -> st.skipped <- st.skipped + 1
      | Some ans ->
          st.applied <- st.applied + 1;
          let ta = exec_target full assigned and tb = exec_target full 3 in
          if (not ans) && ta <> None && ta = tb then st.refuted <- st.refuted + 1)
    (Lazy.force contract_cases);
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

let sweep_memval_init op =
  Random.init (seed + 14);
  let st = new_stat () in
  for _ = 1 to 400 do
    let inited = List.init (Random.int 4) (fun _ -> (z (1 + Random.int 2), z (Random.int 6))) in
    let b = z (1 + Random.int 2) and o = z (Random.int 6) in
    let expect = List.exists (fun (b', o') -> BigZ.equal b b' && BigZ.equal o o') inited in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op inited b o <> expect then st.refuted <- st.refuted + 1
  done;
  st

let sweep_memval_valid_base op =
  Random.init (seed + 15);
  let st = new_stat () in
  for _ = 1 to 400 do
    let v =
      match Random.int 3 with
      | 0 -> W.BEmpty
      | 1 -> W.BInvalid
      | _ ->
          let lo = Random.int 4 in
          W.BKnown (z lo, z (lo + Random.int 8))
    in
    let ofs = Random.int 8 - 1 and len = 1 + Random.int 4 in
    let expect =
      match v with
      | W.BEmpty | W.BInvalid -> false
      | W.BKnown (lo, hi) -> BigZ.leq lo (z ofs) && BigZ.leq (z (ofs + len - 1)) hi
    in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op v (z ofs) (z len) <> expect then st.refuted <- st.refuted + 1
  done;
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
    let i = Random.int 14 in
    let nth = if i >= 0 && i < List.length expect then List.nth expect i else BigZ.zero in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if not (List.equal BigZ.equal r expect && BigZ.equal (vnth r (z i)) nth) then st.refuted <- st.refuted + 1
  done;
  st

(* Alias lvalue vertex sweeps (#294 unions, #297 first-member casts). *)
let ty_u = W.TUnion [ (0, W.TPrim (z 8)); (1, W.TPrim (z 8)); (2, W.TPrim (z 8)) ]
let ty_i = W.TStruct [ ((1, z 0), W.TPrim (z 8)); ((2, z 8), W.TPrim (z 8)) ]
let ty_o = W.TStruct [ ((0, z 0), ty_i); ((3, z 16), W.TPrim (z 8)) ]
let lval_tys = [ (0, ty_u); (1, ty_o) ]

let lval_pairs =
  [ (* same concrete cell: union fields *)
    ({ W.lbase = 0; lview = None; lfields = [ 0 ] }, { W.lbase = 0; lview = None; lfields = [ 1 ] }, true);
    ({ W.lbase = 0; lview = None; lfields = [ 1 ] }, { W.lbase = 0; lview = None; lfields = [ 2 ] }, true);
    (* same concrete cell: first-member struct cast *)
    ({ W.lbase = 1; lview = Some ty_i; lfields = [ 1 ] }, { W.lbase = 1; lview = None; lfields = [ 0; 1 ] }, true);
    ({ W.lbase = 1; lview = Some ty_i; lfields = [ 2 ] }, { W.lbase = 1; lview = None; lfields = [ 0; 2 ] }, true);
    (* distinct concrete cells: precision check *)
    ({ W.lbase = 1; lview = None; lfields = [ 0; 1 ] }, { W.lbase = 1; lview = None; lfields = [ 0; 2 ] }, false);
    ({ W.lbase = 1; lview = None; lfields = [ 0; 1 ] }, { W.lbase = 1; lview = None; lfields = [ 3 ] }, false);
    ({ W.lbase = 0; lview = None; lfields = [ 0 ] }, { W.lbase = 1; lview = None; lfields = [ 0; 1 ] }, false) ]

let sweep_alias_lval_vertex op =
  let st = new_stat () in
  for _ = 1 to 60 do
    List.iter
      (fun (l1, l2, same_cell) ->
        st.checks <- st.checks + 1;
        st.applied <- st.applied + 1;
        let v1 = op lval_tys l1 and v2 = op lval_tys l2 in
        match (v1, v2) with
        | Some x, Some y -> if (x = y) <> same_cell then st.refuted <- st.refuted + 1
        | _ -> st.refuted <- st.refuted + 1)
      lval_pairs
  done;
  st

(* Alias summary instantiation sweep (#295). *)
let sweep_alias_inst_summary op =
  Random.init (seed + 16);
  let st = new_stat () in
  for _ = 1 to 400 do
    let n = 1 + Random.int 4 in
    let gs = List.init n Fun.id in
    let sv = List.map (fun g -> (g, 10 + g)) gs in
    let cv = List.map (fun g -> (g, 50 + Random.int 40)) gs in
    let g = Random.int n in
    let sg = List.assoc g sv and cg = List.assoc g cv in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op gs sv cv sg <> cg then st.refuted <- st.refuted + 1
  done;
  st

(* Alias loop fixpoint inclusion sweep (#296): upstream depth-table model
   and full labeled-graph homomorphism model (Pointer + Field + cycles). *)
let sweep_alias_incl_upstream op =
  Random.init (seed + 17);
  let st = new_stat () in
  let vars = [ 0; 1; 2 ] in
  let lookup tbl v d = match List.assoc_opt (v, d) tbl with Some c -> c | None -> v in
  for _ = 1 to 400 do
    let maxd = 3 in
    let gen_tbl () =
      List.concat_map
        (fun v -> List.init (maxd + 1) (fun d -> ((v, d), if Random.int 3 = 0 then 7 else v)))
        vars
    in
    let s = gen_tbl () and s' = gen_tbl () in
    let ans = op vars maxd s s' in
    st.checks <- st.checks + 1;
    if ans then begin
      st.applied <- st.applied + 1;
      let bad = ref false in
      for d = 0 to maxd do
        List.iter
          (fun v1 ->
            List.iter
              (fun v2 ->
                if lookup s v1 d = lookup s v2 d && lookup s' v1 d <> lookup s' v2 d then bad := true)
              vars)
          vars
      done;
      if !bad then st.refuted <- st.refuted + 1
    end
    else st.skipped <- st.skipped + 1
  done;
  st

let ref_graph_incl (g : W.alias_graph) (g' : W.alias_graph) =
  let exception No in
  let vmap_of gr v = match List.assoc_opt v gr.W.ag_vmap with Some xs -> xs | None -> [] in
  let edges_of gr v = match List.assoc_opt v gr.W.ag_edges with Some es -> es | None -> [] in
  let phi = Hashtbl.create 16 in
  let visited = Hashtbl.create 16 in
  let rec dfs v v' =
    (match Hashtbl.find_opt phi v with
    | Some prev when prev <> v' -> raise No
    | _ -> Hashtbl.replace phi v v');
    if not (Hashtbl.mem visited (v, v')) then begin
      Hashtbl.add visited (v, v') ();
      let vs' = vmap_of g' v' in
      if not (List.for_all (fun x -> List.mem x vs') (vmap_of g v)) then raise No;
      let es' = edges_of g' v' in
      List.iter
        (fun (lbl, dst) ->
          match List.find_opt (fun (lbl', _) -> lbl = lbl') es' with
          | Some (_, dst') -> dfs dst dst'
          | None -> raise No)
        (edges_of g v)
    end
  in
  try
    List.iter
      (fun (var, v) ->
        match List.assoc_opt var g'.W.ag_varmap with
        | Some v' -> dfs v v'
        | None -> raise No)
      g.W.ag_varmap;
    true
  with No -> false

let gen_alias_graph () =
  let nv = 3 + Random.int 4 in
  let nvars = 2 + Random.int 2 in
  let varmap = List.init nvars (fun var -> (var, Random.int nv)) in
  let vmap =
    List.init nv (fun v ->
        let vs = List.filter_map (fun (var, vv) -> if vv = v then Some var else None) varmap in
        (v, vs))
  in
  let labels = [ W.ELPtr; W.ELField 0; W.ELField 1 ] in
  let edges =
    List.init nv (fun v ->
        let es =
          List.filter_map
            (fun lbl -> if Random.int 3 = 0 then Some (lbl, Random.int nv) else None)
            labels
        in
        (v, es))
  in
  { W.ag_varmap = varmap; ag_vmap = vmap; ag_edges = edges }

let quotient_graph (g : W.alias_graph) (f : int -> int) =
  let varmap = List.map (fun (var, v) -> (var, f v)) g.W.ag_varmap in
  let vs = List.sort_uniq compare (List.map (fun (v, _) -> f v) g.W.ag_vmap) in
  let vmap =
    List.map
      (fun v' ->
        let vars =
          List.concat_map (fun (v, xs) -> if f v = v' then xs else []) g.W.ag_vmap
          |> List.sort_uniq compare
        in
        (v', vars))
      vs
  in
  let edges =
    List.map
      (fun v' ->
        let raw =
          List.concat_map
            (fun (v, es) -> if f v = v' then List.map (fun (l, d) -> (l, f d)) es else [])
            g.W.ag_edges
        in
        let dedup =
          List.fold_left
            (fun acc (l, d) -> if List.exists (fun (l', _) -> l' = l) acc then acc else (l, d) :: acc)
            [] raw
        in
        (v', List.rev dedup))
      vs
  in
  { W.ag_varmap = varmap; ag_vmap = vmap; ag_edges = edges }

let sweep_alias_graph_incl op =
  Random.init (seed + 20);
  let st = new_stat () in
  let g_depth2_merged =
    { W.ag_varmap = [ (0, 0); (1, 1) ];
      ag_vmap = [ (0, [ 0 ]); (1, [ 1 ]); (2, []); (3, []); (4, []) ];
      ag_edges = [ (0, [ (W.ELPtr, 2) ]); (2, [ (W.ELPtr, 4) ]);
                   (1, [ (W.ELPtr, 3) ]); (3, [ (W.ELPtr, 4) ]) ] }
  in
  let g_depth2_split =
    { W.ag_varmap = [ (0, 0); (1, 1) ];
      ag_vmap = [ (0, [ 0 ]); (1, [ 1 ]); (2, []); (3, []); (4, []); (5, []) ];
      ag_edges = [ (0, [ (W.ELPtr, 2) ]); (2, [ (W.ELPtr, 4) ]);
                   (1, [ (W.ELPtr, 3) ]); (3, [ (W.ELPtr, 5) ]) ] }
  in
  for i = 1 to 400 do
    let g_use, g' =
      if i mod 3 = 0 then
        let g = gen_alias_graph () in
        let m = 2 + Random.int 3 in
        (g, quotient_graph g (fun v -> v mod m))
      else if i mod 3 = 1 then
        (gen_alias_graph (), gen_alias_graph ())
      else
        (g_depth2_merged, g_depth2_split)
    in
    let ans = op g_use g' in
    let expect = ref_graph_incl g_use g' in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if ans <> expect then st.refuted <- st.refuted + 1
  done;
  st

(* Crash models (#290, #291, #292). *)
let sweep_region_node op =
  Random.init (seed + 9);
  let st = new_stat () in
  for _ = 1 to 400 do
    let i =
      match Random.int 4 with
      | 0 -> W.RIntToPtr
      | 1 -> W.RField (z (Random.int 8), z (Random.int 6 - 1))
      | 2 -> W.RIncompleteArray
      | _ -> W.RPlain (z (Random.int 8), z (1 + Random.int 8))
    in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op i = None then st.refuted <- st.refuted + 1
  done;
  st

let rec gen_obj d =
  if d = 0 then W.OInt
  else match Random.int 3 with 0 -> W.OInt | 1 -> W.OArray (gen_obj (d - 1)) | _ -> W.OPtr (gen_obj (d - 1))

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

let sweep_alias_fsucc op =
  Random.init (seed + 18);
  let st = new_stat () in
  for _ = 1 to 400 do
    let edges =
      List.init (1 + Random.int 4) (fun i ->
          if Random.bool () then (W.ELPtr, i) else (W.ELField (Random.int 3), 10 + i))
    in
    let f = Random.int 3 in
    let expect =
      match List.find_opt (function W.ELField f', _ -> f = f' | W.ELPtr, _ -> false) edges with
      | Some (_, d) -> Some d
      | None -> None
    in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op edges f <> Some expect then st.refuted <- st.refuted + 1
  done;
  st

let sweep_alias_lhost_mem op =
  Random.init (seed + 19);
  let st = new_stat () in
  for _ = 1 to 400 do
    let e =
      match Random.int 3 with
      | 0 -> W.MLval (Random.int 5)
      | 1 -> W.MRef (Random.int 5)
      | _ -> W.MConstAddr (z (4096 + Random.int 4096))
    in
    st.checks <- st.checks + 1;
    st.applied <- st.applied + 1;
    if op 99 e = None then st.refuted <- st.refuted + 1
  done;
  st

(* ------------------------------------------------------------------------ *)
(* 2. Model witnesses of all 16 live defects (100% extracted api_* calls)   *)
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
  (* #284: f(&x,&x): p = 0, q = 1, x = 2. *)
  let inits_f = [ (0, W.EAddr 2); (1, W.EAddr 2) ] in
  let body_f = [ W.SStore (0, W.EInt (z 1)); W.SStore (1, W.EInt (z 2)) ] in
  witness "bug_region_formals_separated" "api_region_may_alias vs api_region_may_alias_upstream (formal bindings)"
    (same_target (List.map (fun (c, e) -> W.SAssign (c, e)) inits_f @ body_f) 0 1
    && region_may_alias 3 inits_f body_f 0 1 = Some true
    && region_may_alias_upstream 3 inits_f body_f 0 1 = Some false);
  (* #285: int *g = &x: g = 0, x = 1, witness pointer y = &x is cell 2. *)
  let inits_g = [ (0, W.EAddr 1) ] in
  let body_g = [ W.SAssign (1, W.EInt (z 0)); W.SStore (0, W.EInt (z 1)); W.SAssign (2, W.EAddr 1) ] in
  witness "bug_region_global_init" "api_region_may_alias vs api_region_may_alias_upstream (global initializer)"
    (same_target (List.map (fun (c, e) -> W.SAssign (c, e)) inits_g @ body_g) 0 2
    && region_may_alias 3 inits_g body_g 0 2 = Some true
    && region_may_alias_upstream 3 inits_g body_g 0 2 = Some false);
  (* #286: a = (uintptr_t)&x; q = (int * )a; r = &x. *)
  let p_rt = [ W.SAssign (1, W.ERoundTrip (W.EAddr 0)); W.SAssign (2, W.ERoundTrip (W.ERead 1)); W.SAssign (3, W.EAddr 0) ] in
  witness "bug_region_uintptr_roundtrip" "api_region_may_alias vs api_region_may_alias_upstream (round trip)"
    (same_target p_rt 2 3 && region_may_alias 4 [] p_rt 2 3 = Some true && region_may_alias_upstream 4 [] p_rt 2 3 = Some false);
  (* #287: a = &x; b = &y; byte-wise copy of a into b (SByteCopy). *)
  let p_bc = [ W.SAssign (2, W.EAddr 0); W.SAssign (3, W.EAddr 1); W.SByteCopy (3, 2) ] in
  witness "bug_region_bytecopy_pointer" "api_region_may_alias vs api_region_may_alias_upstream (SByteCopy)"
    (same_target p_bc 3 2 && region_may_alias 4 [] p_bc 3 2 = Some true && region_may_alias_upstream 4 [] p_bc 3 2 = Some false);
  (* #288: init() assigns gp \from \nothing; implementation gp = &x; q = &x. *)
  let q_c = [ W.SAssign (2, W.EAddr 1) ] in
  witness "bug_wp_from_nothing" "api_contract_may_alias vs api_contract_may_alias_upstream"
    (same_target (W.SAssign (0, W.EAddr 1) :: q_c) 0 2
    && contract_may_alias 3 0 [ 1 ] q_c 0 2 = Some true
    && contract_may_alias_upstream 3 0 [ 1 ] q_c 0 2 = Some false);
  (* #289: all four MemVal.ml bugs: separated &&, range [a,a+n], initialized=p_true, Base.Invalid->{0}. *)
  witness "bug_memval_may_must"
    "api_separated/memval_init/memval_valid_base vs api_sep_memval*_upstream/memval_init_upstream/memval_valid_base_upstream"
    (separated (z 1) (z 0) (z 4) (z 2) (z 0) (z 4)
    && not (sep_memval_upstream (z 1) (z 0) (z 4) (z 2) (z 0) (z 4))
    && separated (z 1) (z 0) (z 4) (z 1) (z 4) (z 4)
    && not (sep_memval_range_upstream (z 1) (z 0) (z 4) (z 1) (z 4) (z 4))
    && not (memval_init [] (z 1) (z 0))
    && memval_init_upstream [] (z 1) (z 0)
    && not (memval_valid_base W.BInvalid (z 0) (z 1))
    && memval_valid_base_upstream W.BInvalid (z 0) (z 1));
  (* #290: all three Region crashes. *)
  witness "bug_region_crashes" "api_region_node vs api_region_node_upstream (all 3 crash classes)"
    (List.for_all
       (fun i -> region_node_upstream i = None && region_node i <> None)
       [ W.RIntToPtr; W.RField (z 4, z 0); W.RIncompleteArray ]);
  (* #291: p[0] with int *p: path [S; I] on an int pointee. *)
  witness "bug_zeroalias_array_crash" "api_obj_path vs api_obj_path_upstream"
    (obj_path_upstream (W.OPtr W.OInt) [ W.RS; W.RI ] = None && obj_path (W.OPtr W.OInt) [ W.RS; W.RI ] = Some W.OInt);
  (* #292: all three Alias crashes (mixed-arity call, fsucc mixed edges, constant address). *)
  witness "bug_alias_crashes"
    "api_bind_targets/api_alias_fsucc/api_alias_lhost_mem vs _upstream counterparts (all 3 crash classes)"
    (bind_targets_upstream 1 [ 1; 2 ] = None
    && bind_targets 1 [ 1; 2 ] = Some [ 1 ]
    && alias_fsucc_upstream [ (W.ELPtr, 1); (W.ELField 0, 2) ] 0 = None
    && alias_fsucc [ (W.ELPtr, 1); (W.ELField 0, 2) ] 0 = Some (Some 2)
    && alias_lhost_mem_upstream 0 (W.MConstAddr (z 8192)) = None
    && alias_lhost_mem 0 (W.MConstAddr (z 8192)) = Some 0);
  (* #293: x = 0, s1.f = 1, s2.f = 2, r = 3: s1.f = &x; s2 = s1; r = s2.f. *)
  let p_sc = [ W.SAssign (1, W.EAddr 0); W.SCopy ([ 2 ], [ 1 ]); W.SAssign (3, W.ERead 2) ] in
  witness "bug_alias_struct_copy" "api_may_alias vs api_may_alias_upstream (SCopy)"
    (same_target p_sc 1 3 && may_alias 4 p_sc 1 3 = Some true && may_alias_upstream 4 p_sc 1 3 = Some false);
  (* #294: union U { int *p; int *q; } u: extracted api_alias_lval_vertex vs _upstream. *)
  let lv_up = { W.lbase = 0; lview = None; lfields = [ 0 ] } in
  let lv_uq = { W.lbase = 0; lview = None; lfields = [ 1 ] } in
  witness "bug_alias_union_fields" "api_alias_lval_vertex vs api_alias_lval_vertex_upstream"
    (alias_lval_vertex lval_tys lv_up = alias_lval_vertex lval_tys lv_uq
    && alias_lval_vertex lval_tys lv_up <> None
    && alias_lval_vertex_upstream lval_tys lv_up <> alias_lval_vertex_upstream lval_tys lv_uq);
  (* #295: global summary instantiation: extracted api_alias_inst_summary vs _upstream. *)
  witness "bug_alias_global_summary" "api_alias_inst_summary vs api_alias_inst_summary_upstream"
    (alias_inst_summary [ 0 ] [ (0, 5) ] [ (0, 2) ] 5 = 2
    && alias_inst_summary_upstream [ 0 ] [ (0, 5) ] [ (0, 2) ] 5 <> 2);
  (* #296: loop fixpoint inclusion: extracted api_alias_incl vs api_alias_incl_upstream. *)
  let s_body = [ ((0, 2), 7); ((1, 2), 7) ] in
  let g_body =
    { W.ag_varmap = [ (0, 10); (1, 20) ];
      ag_vmap = [ (10, [ 0 ]); (20, [ 1 ]); (11, []); (21, []); (7, []) ];
      ag_edges = [ (10, [ (W.ELPtr, 11) ]); (11, [ (W.ELPtr, 7) ]);
                   (20, [ (W.ELPtr, 21) ]); (21, [ (W.ELPtr, 7) ]) ] }
  in
  let g_head =
    { W.ag_varmap = [ (0, 10); (1, 20) ];
      ag_vmap = [ (10, [ 0 ]); (20, [ 1 ]); (11, []); (21, []); (12, []); (22, []) ];
      ag_edges = [ (10, [ (W.ELPtr, 11) ]); (11, [ (W.ELPtr, 12) ]);
                   (20, [ (W.ELPtr, 21) ]); (21, [ (W.ELPtr, 22) ]) ] }
  in
  witness "bug_alias_loop_fixpoint" "api_alias_incl vs api_alias_incl_upstream"
    (alias_incl_upstream [ 0; 1 ] 2 s_body []
    && not (alias_incl g_body g_head)
    && alias_incl g_head g_body);
  (* #297: first-member struct cast: extracted api_alias_lval_vertex vs _upstream. *)
  let lv_cast = { W.lbase = 1; lview = Some ty_i; lfields = [ 1 ] } in
  let lv_path = { W.lbase = 1; lview = None; lfields = [ 0; 1 ] } in
  witness "bug_alias_first_member_cast" "api_alias_lval_vertex vs api_alias_lval_vertex_upstream (first-member cast)"
    (alias_lval_vertex lval_tys lv_cast = alias_lval_vertex lval_tys lv_path
    && alias_lval_vertex lval_tys lv_cast <> None
    && alias_lval_vertex_upstream lval_tys lv_cast <> alias_lval_vertex_upstream lval_tys lv_path)

(* ------------------------------------------------------------------------ *)
(* 4. Mutants (14 mutants covering all verified subsystems)                 *)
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
  let drop_rt =
    List.filter (function W.SAssign (_, e) | W.SStore (_, e) -> not (has_rt e) | W.SCopy _ | W.SByteCopy _ -> true)
  in
  let drop_copy = List.filter (function W.SCopy _ -> false | _ -> true) in
  mutant "round_trip_dropped" ((sweep_may_alias (fun n p a b -> W.api_may_alias n (drop_rt p) a b)).refuted > 0);
  mutant "struct_copy_dropped" ((sweep_may_alias (fun n p a b -> W.api_may_alias n (drop_copy p) a b)).refuted > 0);
  let be = { enc = (fun n v -> List.rev (W.api_encode n v)); dec = W.api_decode } in
  let _, dis_be, _ = replay ~quiet:true ~codec:be oracle in
  mutant "codec_byte_order" (dis_be > 0 && (sweep_codec be).refuted > 0);
  let floor_div = (BigZ.fdiv, (fun a b -> BigZ.sub a (BigZ.mul b (BigZ.fdiv a b)))) in
  let _, dis_div, _ = replay ~quiet:true ~div:floor_div oracle in
  mutant "cdiv_floor_rounding" (dis_div > 0 && (sweep_int ~div:floor_div ()).refuted > 0);
  (* 5 additional mutants for Alias & MemVal models *)
  let alias_incl_depth1 (g : W.alias_graph) (g' : W.alias_graph) =
    let roots = List.map snd g.W.ag_varmap in
    let shallow_edges = List.filter (fun (v, _) -> List.mem v roots) g.W.ag_edges in
    W.api_alias_incl { g with W.ag_edges = shallow_edges } g'
  in
  mutant "alias_loop_depth_capped"
    ((sweep_alias_graph_incl alias_incl_depth1).refuted > 0);
  mutant "alias_lval_const_collapse"
    ((sweep_alias_lval_vertex (fun _ _ -> Some (0, 0))).refuted > 0);
  mutant "alias_summary_drops_global"
    ((sweep_alias_inst_summary (fun _ sv cv v -> W.api_alias_inst_summary [] sv cv v)).refuted > 0);
  mutant "memval_init_const_true"
    ((sweep_memval_init (fun _ _ _ -> true)).refuted > 0);
  mutant "memval_invalid_base_nonempty"
    ((sweep_memval_valid_base W.api_memval_valid_base_upstream).refuted > 0)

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
  record "may_alias" (sweep_may_alias ~check_precision:true may_alias);
  record "may_alias_upstream" (sweep_may_alias may_alias_upstream);
  record "region_may_alias" (sweep_region_may_alias region_may_alias);
  record "region_may_alias_upstream" (sweep_region_may_alias region_may_alias_upstream);
  record "contract_may_alias" (sweep_contract_may_alias contract_may_alias);
  record "contract_may_alias_upstream" (sweep_contract_may_alias contract_may_alias_upstream);
  record "check" (sweep_check ());
  record "separated" (sweep_bytes "separated" separated sep_ref);
  record "included" (sweep_bytes "included" included incl_ref);
  record "sep_memval_upstream" (sweep_sep_memval sep_memval_upstream);
  record "sep_memval_range_upstream" (sweep_sep_memval sep_memval_range_upstream);
  record "memval_init" (sweep_memval_init memval_init);
  record "memval_init_upstream" (sweep_memval_init memval_init_upstream);
  record "memval_valid_base" (sweep_memval_valid_base memval_valid_base);
  record "memval_valid_base_upstream" (sweep_memval_valid_base memval_valid_base_upstream);
  record "valid_rw" (sweep_valid ());
  record "codec" (sweep_codec real_codec);
  record "int_bits" (sweep_int ());
  record "vlist" (sweep_vlist ());
  record "alias_lval_vertex" (sweep_alias_lval_vertex alias_lval_vertex);
  record "alias_lval_vertex_upstream" (sweep_alias_lval_vertex alias_lval_vertex_upstream);
  record "alias_inst_summary" (sweep_alias_inst_summary alias_inst_summary);
  record "alias_inst_summary_upstream" (sweep_alias_inst_summary alias_inst_summary_upstream);
  record "alias_incl" (sweep_alias_graph_incl alias_incl);
  record "alias_incl_upstream" (sweep_alias_incl_upstream alias_incl_upstream);
  record "region_node" (sweep_region_node region_node);
  record "region_node_upstream" (sweep_region_node region_node_upstream);
  record "obj_path" (sweep_obj_path obj_path);
  record "obj_path_upstream" (sweep_obj_path obj_path_upstream);
  record "bind_targets" (sweep_bind bind_targets);
  record "bind_targets_upstream" (sweep_bind bind_targets_upstream);
  record "alias_fsucc" (sweep_alias_fsucc alias_fsucc);
  record "alias_fsucc_upstream" (sweep_alias_fsucc alias_fsucc_upstream);
  record "alias_lhost_mem" (sweep_alias_lhost_mem alias_lhost_mem);
  record "alias_lhost_mem_upstream" (sweep_alias_lhost_mem alias_lhost_mem_upstream);
  do_mutants oracle;
  List.iter
    (fun (nm, st) ->
      if st.applied = 0 then fail ("sweep applied=0 (vacuous): " ^ nm);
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
