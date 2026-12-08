(* Live Frama-C probe (Parts B, C, D), loaded after the analyses with
     frama-c FILE [analyses] -then -load-module ./diff_probe_upstream.cmxs

   It never links the extracted model: it only reads and drives the live
   kernel and writes JSON (DIFF_PROBE_OUT) that diff_driver.py hands to the
   native harness (diff_probe_extracted.ml) and compares.

   DIFF_PROBE_MODE:
   - script  : emits the statuses of DIFF_EMITS on named code annotations
               ("E:name:T|DK|FIR|FAR:hyp,hyp;..."), then queries
               Property_status.Feedback.get in each order of DIFF_QUERY
               ("A,D;D,A"), clearing the consolidation memo between orders
               (an emission on a fresh property), and dumps the dependency
               graph the kernel actually stored (emitter lists in the order
               of Property_status.get, hypothesis lists verbatim, after the
               queries, so the reachability hypotheses the kernel adds are
               included);
   - prefix  : same, querying every named code annotation whose name starts
               with DIFF_QUERY_PREFIX, in name order (Part C);
   - graphs  : Part D.1 random graphs from DIFF_GRAPHS on fresh
               probe-created IPOther properties, one fresh copy per
               (graph, query order);
   - literals: Part D.2 Floating_point.pretty / Logic_const.treal text of
               the binary64 values of DIFF_LITERALS (decimal bit patterns);
   - infer   : Part D.3 generated assigns / allocates of the f_* prototypes
               and functions (Populate_spec) and the generated assigns of
               every inline asm statement (Asm_contracts). *)

open Cil_types

let emitters =
  Array.init 4 (fun i ->
      Emitter.create (Printf.sprintf "DiffE%d" (i + 1)) [ Emitter.Property_status ] ~correctness:[] ~tuning:[])
let reset_emitter = Emitter.create "DiffReset" [ Emitter.Property_status ] ~correctness:[] ~tuning:[]

let env k = Sys.getenv_opt k
let segment = ref 0
let out_file () = match env "DIFF_PROBE_OUT" with Some f -> f | None -> "probe_out.json"

(* ---------------------------------------------------------------- JSON *)
let js s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
       match c with
       | '"' -> Buffer.add_string b "\\\""
       | '\\' -> Buffer.add_string b "\\\\"
       | '\n' -> Buffer.add_string b "\\n"
       | c when Char.code c < 32 || Char.code c > 126 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
       | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b
let jl l = "[" ^ String.concat ", " l ^ "]"
let jo l = "{" ^ String.concat ", " (List.map (fun (k, v) -> js k ^ ": " ^ v) l) ^ "}"

(* -------------------------------------------------------------- status *)
let feedback_name (s : Property_status.Feedback.t) =
  match s with
  | Never_tried -> "CNeverTried" | Considered_valid -> "CConsideredValid" | Valid -> "CValid"
  | Valid_under_hyp -> "CValidUnderHyp" | Unknown -> "CUnknown" | Invalid -> "CInvalid"
  | Invalid_under_hyp -> "CInvalidUnderHyp" | Invalid_but_dead -> "CInvalidButDead"
  | Valid_but_dead -> "CValidButDead" | Unknown_but_dead -> "CUnknownButDead"
  | Inconsistent -> "CInconsistent"

let emitted_name (s : Property_status.emitted_status) =
  match s with True -> "T" | Dont_know -> "DK" | False_if_reachable -> "FIR" | False_and_reachable -> "FAR"

(* replica of Property_status.property_kind restricted to the model's kinds *)
let rec is_admitted = function
  | Property.IPPredicate ip -> ip.ip_pred.ip_content.tp_kind = Admit
  | IPCodeAnnot ca ->
    (match ca.ica_ca.annot_content with
     | AAssert (_, tp) | AInvariant (_, _, tp) -> tp.tp_kind = Admit
     | _ -> false)
  | IPPropertyInstance i -> is_admitted i.ii_ip
  | _ -> false
let is_verifiable = function
  | Property.IPPredicate { ip_kind = PKEnsures _ | PKTerminates; ip_kf = kf }
  | IPAssigns { ias_kf = kf } | IPFrom { if_kf = kf } | IPAllocation { ial_kf = kf } ->
    Kernel_function.has_definition kf
  | _ -> true
let is_check = function
  | Property.IPCodeAnnot ca ->
    (match ca.ica_ca.annot_content with
     | AAssert (_, tp) | AInvariant (_, _, tp) -> tp.tp_kind = Check
     | _ -> false)
  | _ -> false
let kind_name p =
  match p with
  | Property.IPReachable _ | IPAxiomatic _ | IPBehavior _ -> "normal"
  | _ when Property.has_status p ->
    if is_admitted p then "admit" else if not (is_verifiable p) then "unverif" else if is_check p then "check" else "normal"
  | _ -> "normal"

(* ---------------------------------------------------- property ids/dump *)
type ids = { tbl : int Property.Hashtbl.t; mutable next : int; mutable order : Property.t list }
let new_ids start = { tbl = Property.Hashtbl.create 17; next = start; order = [] }
let id_of ids p =
  try Property.Hashtbl.find ids.tbl p
  with Not_found ->
    let i = ids.next in
    ids.next <- i + 1;
    Property.Hashtbl.add ids.tbl p i;
    ids.order <- p :: ids.order;
    i
let fix_id ids p i = Property.Hashtbl.replace ids.tbl p i; ids.order <- p :: ids.order

let emitter_ids = Hashtbl.create 7
let emitter_id e =
  let n = Emitter.Usable_emitter.get_name e in
  try Hashtbl.find emitter_ids n
  with Not_found ->
    let i = Hashtbl.length emitter_ids + 1 in
    Hashtbl.add emitter_ids n i;
    i

(* emitters of [p] in the order of Property_status.get, then the others *)
let emissions p =
  let all = Property_status.fold_on_statuses (fun ewp s acc -> (ewp, s) :: acc) p [] |> List.rev in
  let first =
    match Property_status.get p with
    | Property_status.Never_tried -> []
    | Best (_, l) -> l
    | Inconsistent i -> i.valid @ i.invalid
  in
  let same a (b : Property_status.emitter_with_properties) = Emitter.Usable_emitter.equal a.Property_status.emitter b.emitter in
  let st ewp = try snd (List.find (fun (e, _) -> same e ewp) all) with Not_found -> Property_status.Dont_know in
  List.map (fun e -> (e, st e)) first @ List.filter (fun (e, _) -> not (List.exists (same e) first)) all

let dump_nodes ids roots =
  let seen = Property.Hashtbl.create 17 in
  let nodes = ref [] in
  let rec visit p =
    if not (Property.Hashtbl.mem seen p) then begin
      Property.Hashtbl.add seen p ();
      let id = id_of ids p in
      let ems = emissions p in
      let ej =
        List.map
          (fun ((ewp : Property_status.emitter_with_properties), s) ->
             jo [ ("e", string_of_int (emitter_id ewp.emitter)); ("s", js (emitted_name s));
                  ("h", jl (List.map (fun h -> string_of_int (id_of ids h)) ewp.properties)) ])
          ems
      in
      nodes := jo [ ("id", string_of_int id); ("kind", js (kind_name p));
                    ("name", js (Format.asprintf "%a" Property.short_pretty p)); ("ems", jl ej) ] :: !nodes;
      List.iter (fun ((ewp : Property_status.emitter_with_properties), _) -> List.iter visit ewp.properties) ems
    end
  in
  List.iter visit roots;
  List.rev !nodes

(* clear Consolidated_status: any emission clears the dependencies of
   Property_status' state, so emit once on a fresh property *)
let reset_count = ref 0
let reset_memo () =
  incr reset_count;
  let p = Property.ip_other (Printf.sprintf "diff_reset_%d" !reset_count) (OLGlob Kernel.gen_loc) in
  Property_status.emit reset_emitter ~hyps:[] p Property_status.Dont_know

(* --------------------------------------------------- named annotations *)
let named () =
  let l = ref [] in
  Annotations.iter_all_code_annot (fun stmt _ ca ->
      let names =
        match ca.annot_content with
        | AAssert (_, p) | AInvariant (_, _, p) -> p.tp_statement.pred_name
        | _ -> []
      in
      let kf = Kernel_function.find_englobing_kf stmt in
      List.iter (fun n -> l := (n, Property.ip_of_code_annot_single kf stmt ca) :: !l) names);
  !l
let find_named tbl n = try List.assoc n tbl with Not_found -> failwith ("diff probe: no annotation named " ^ n)

let status_of = function
  | "T" -> Property_status.True | "DK" -> Dont_know | "FIR" -> False_if_reachable | "FAR" -> False_and_reachable
  | s -> failwith ("diff probe: status " ^ s)

let split c s = List.filter (fun x -> x <> "") (String.split_on_char c s)

let query_orders tbl orders =
  List.mapi
    (fun k names ->
       if k > 0 then reset_memo ();
       List.map
         (fun n ->
            let s = feedback_name (Property_status.Feedback.get (find_named tbl n)) in
            Format.printf "[diff-probe] order %d consolidated %s: %s@." (k + 1) n s;
            (n, s))
         names)
    orders

let run_named orders =
  let tbl = named () in
  (match env "DIFF_EMITS" with
   | None -> ()
   | Some sc ->
     List.iter
       (fun item ->
          match String.split_on_char ':' item with
          | [ e; n; s; hyps ] ->
            let hyps = List.map (find_named tbl) (split ',' hyps) in
            Property_status.emit emitters.(int_of_string e - 1) ~hyps (find_named tbl n) (status_of s)
          | _ -> failwith ("diff probe: emission " ^ item))
       (split ';' sc));
  reset_memo ();
  let orders = orders tbl in
  (* evidence that the analyses ran before the hook *)
  let tried =
    List.length (List.filter (fun (_, p) -> match Property_status.get p with Property_status.Never_tried -> false | _ -> true) tbl)
  in
  let res = query_orders tbl orders in
  let ids = new_ids 1 in
  List.iter (fun r -> List.iter (fun (n, _) -> ignore (id_of ids (find_named tbl n))) r) res;
  let roots = List.rev ids.order in
  let nodes = dump_nodes ids roots in
  let cases =
    List.mapi
      (fun k r ->
         jo [ ("order", string_of_int (k + 1));
              ("queries", jl (List.map (fun (n, _) -> string_of_int (id_of ids (find_named tbl n))) r));
              ("names", jl (List.map (fun (n, _) -> js n) r));
              ("live", jl (List.map (fun (_, s) -> js s) r)) ])
      res
  in
  let enames = Hashtbl.fold (fun n i acc -> (string_of_int i, js n) :: acc) emitter_ids [] in
  let oc = open_out (out_file ()) in
  output_string oc
    (jo [ ("mode", js "named"); ("segment", string_of_int !segment); ("tried_annotations", string_of_int tried);
          ("emitters", jo (List.sort compare enames)); ("nodes", jl nodes); ("orders", jl cases) ]);
  output_string oc "\n";
  close_out oc

(* ----------------------------------------------------------- D.1 graphs *)
let stmts_of_f () =
  let kf = Globals.Functions.find_by_name "diff_graph_anchor" in
  let fd = Kernel_function.get_definition kf in
  let ss = List.filter (fun s -> match s.skind with Instr _ -> true | _ -> false) fd.sallstmts in
  kf, ss

let run_graphs file =
  let kf, ss = stmts_of_f () in
  let st i = List.nth ss i in
  let anchor i = Property.ip_other (Printf.sprintf "diff_anchor_%d" i) (OLStmt (kf, st i)) in
  let reach = Array.init 3 (fun i -> Property.ip_reachable_ppt (anchor i)) in
  (* R2 reachable (True): FIR at s2 consolidates Invalid; R3 Dont_know *)
  Property_status.emit emitters.(3) ~hyps:[] reach.(1) Property_status.True;
  Property_status.emit emitters.(3) ~hyps:[] reach.(2) Property_status.Dont_know;
  let lines = In_channel.with_open_text file In_channel.input_lines in
  let graphs = ref [] in
  List.iter
    (fun l ->
       match split ' ' l with
       | "G" :: gid :: _ -> graphs := (gid, ref [], ref [], ref []) :: !graphs
       | "N" :: k :: loc :: _ -> (match !graphs with (_, ns, _, _) :: _ -> ns := (int_of_string k, int_of_string loc) :: !ns | [] -> ())
       | "E" :: k :: e :: s :: hyps -> (match !graphs with (_, _, es, _) :: _ -> es := (int_of_string k, int_of_string e, s, hyps) :: !es | [] -> ())
       | "O" :: q -> (match !graphs with (_, _, _, os) :: _ -> os := List.map int_of_string q :: !os | [] -> ())
       | _ -> ())
    lines;
  let cases = ref [] in
  List.iter
    (fun (gid, ns, es, os) ->
       List.iteri
         (fun oi order ->
            let props = Hashtbl.create 7 in
            List.iter
              (fun (k, loc) ->
                 Hashtbl.add props k
                   (Property.ip_other (Printf.sprintf "g%s_o%d_n%d" gid oi k) (OLStmt (kf, st (loc - 1)))))
              (List.rev !ns);
            let hp h = match h with
              | "R1" -> reach.(0) | "R2" -> reach.(1) | "R3" -> reach.(2)
              | h -> Hashtbl.find props (int_of_string h) in
            List.iter
              (fun (k, e, s, hyps) ->
                 Property_status.emit emitters.(e - 1) ~hyps:(List.map hp hyps) (Hashtbl.find props k) (status_of s))
              (List.rev !es);
            let live = List.map (fun q -> feedback_name (Property_status.Feedback.get (Hashtbl.find props q))) order in
            let ids = new_ids 1000 in
            Array.iteri (fun i r -> fix_id ids r (101 + i)) reach;
            List.iter (fun (k, _) -> fix_id ids (Hashtbl.find props k) k) (List.rev !ns);
            let nodes = dump_nodes ids (List.map (fun (k, _) -> Hashtbl.find props k) (List.rev !ns)) in
            cases :=
              jo [ ("case", js (Printf.sprintf "g%s_o%d" gid oi)); ("nodes", jl nodes);
                   ("queries", jl (List.map string_of_int order)); ("live", jl (List.map js live)) ]
              :: !cases)
         (List.rev !os))
    (List.rev !graphs);
  let oc = open_out (out_file ()) in
  output_string oc (jo [ ("mode", js "graphs"); ("cases", jl (List.rev !cases)) ]);
  output_string oc "\n";
  close_out oc;
  Format.printf "[diff-probe] %d graph cases@." (List.length !cases)

(* --------------------------------------------------------- D.2 literals *)
let run_literals file =
  let lines = In_channel.with_open_text file In_channel.input_lines in
  let rows =
    List.filter_map
      (fun l ->
         match split ' ' l with
         | [ b ] ->
           let f = Int64.float_of_bits (Int64.of_string ("0u" ^ b)) in
           let t1 = Format.asprintf "%a" Floating_point.pretty f in
           let t2 =
             match (Logic_const.treal f).term_node with
             | TConst (LReal r) -> r.r_literal
             | _ -> "?"
           in
           Some (jo [ ("bits", js b); ("pretty", js t1); ("treal", js t2) ])
         | _ -> None)
      lines
  in
  let oc = open_out (out_file ()) in
  output_string oc (jo [ ("mode", js "literals"); ("rows", jl rows) ]);
  output_string oc "\n";
  close_out oc;
  Format.printf "[diff-probe] %d literals@." (List.length rows)

(* ------------------------------------------------------------ D.3 infer *)
let term_str t = Format.asprintf "%a" Printer.pp_term t.it_content
let assigns_json = function
  | WritesAny -> js "ANY"
  | Writes l -> jl (List.map (fun (it, _) -> js (term_str it)) l)
let alloc_json = function
  | FreeAllocAny -> js "ANY"
  | FreeAlloc (f, a) -> jl (List.map (fun it -> js ("free:" ^ term_str it)) f @ List.map (fun it -> js ("alloc:" ^ term_str it)) a)

let run_infer () =
  let funs = ref [] in
  Globals.Functions.iter (fun kf ->
      let name = Kernel_function.get_name kf in
      if String.length name > 2 && String.sub name 0 2 = "f_" then begin
        Populate_spec.populate_funspec ~do_body:true kf [ `Assigns; `Allocates ];
        let spec = Annotations.funspec kf in
        let a, al =
          match List.find_opt Cil.is_default_behavior spec.spec_behavior with
          | Some b -> assigns_json b.b_assigns, alloc_json b.b_allocation
          | None -> js "ANY", js "ANY"
        in
        funs := jo [ ("name", js name); ("has_body", string_of_bool (Kernel_function.has_definition kf));
                     ("assigns", a); ("allocates", al) ] :: !funs
      end);
  let asms = ref [] in
  Globals.Functions.iter (fun kf ->
      if Kernel_function.has_definition kf then
        List.iter
          (fun s ->
             match s.skind with
             | Instr (Asm _) ->
               let a =
                 List.concat_map
                   (fun ca ->
                      match ca.annot_content with
                      | AStmtSpec (_, spec) ->
                        List.filter_map
                          (fun b -> if Cil.is_default_behavior b then Some (assigns_json b.b_assigns) else None)
                          spec.spec_behavior
                      | _ -> [])
                   (Annotations.code_annot s)
               in
               let line = Fileloc.line (Cil_datatype.Stmt.loc s) in
               asms := jo [ ("fun", js (Kernel_function.get_name kf)); ("line", string_of_int line);
                            ("assigns", match a with [ x ] -> x | [] -> js "NONE" | x :: _ -> x) ] :: !asms
             | _ -> ())
          (Kernel_function.get_definition kf).sallstmts);
  let oc = open_out (out_file ()) in
  output_string oc
    (jo [ ("mode", js "infer"); ("mode_option", js (Kernel.GeneratedSpecMode.get ()));
          ("functions", jl (List.rev !funs)); ("asm", jl (List.rev !asms)) ]);
  output_string oc "\n";
  close_out oc;
  Format.printf "[diff-probe] %d functions, %d asm statements@." (List.length !funs) (List.length !asms)

(* --------------------------------------------------------------- main *)
(* The hook runs at the end of every -then segment (after the analyses of
   that segment, whose plug-ins registered their main first): the named
   modes run each time and the last segment's dump wins; the sweeps run
   once. *)
let done_ = ref false
let run () =
  incr segment;
  Format.printf "[diff-probe] segment %d@." !segment;
  let once f = if not !done_ then (done_ := true; f ()) in
  begin
    match env "DIFF_PROBE_MODE" with
    | Some "script" ->
      run_named (fun _ ->
          List.map (split ',') (split ';' (Option.value ~default:"" (env "DIFF_QUERY"))))
    | Some "prefix" ->
      let pre = Option.value ~default:"k" (env "DIFF_QUERY_PREFIX") in
      run_named (fun tbl ->
          [ List.sort_uniq compare
              (List.filter_map
                 (fun (n, _) -> if String.length n >= String.length pre && String.sub n 0 (String.length pre) = pre then Some n else None)
                 tbl) ])
    | Some "graphs" -> once (fun () -> run_graphs (Option.get (env "DIFF_GRAPHS")))
    | Some "literals" -> once (fun () -> run_literals (Option.get (env "DIFF_LITERALS")))
    | Some "infer" -> once run_infer
    | _ -> Format.printf "[diff-probe] DIFF_PROBE_MODE not set@."
  end

let () = Boot.Main.extend run
