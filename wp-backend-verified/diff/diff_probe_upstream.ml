(* Part D: in-process probe of live Frama-C WP (loaded with -load-module).
   Writes JSONL rows to $DIFF_D_OUT, tagged with $DIFF_D_NAME:
   - {"kind":"steps", ...}: the step tree of every WP goal with the global
     step ids of Conditions.index (what ProofScript selections refer to);
   - {"kind":"lit", ...}: Cfloat.code_lit under -wp-model real on every
     literal of $DIFF_D_LITS (one per line): the exact rational WP uses, or
     the error it raises;
   - {"kind":"name", ...}: LogicUsage.get_name of every logic function, in
     declaration order (lv_id).
   The native model (partd_model.ml) recomputes all three with the
   extracted _upstream functions. *)
open Frama_c_kernel
open Wp

let name = try Sys.getenv "DIFF_D_NAME" with Not_found -> "?"

let emit (j : Yojson.Basic.t) =
  match Sys.getenv_opt "DIFF_D_OUT" with
  | None -> ()
  | Some f ->
    let oc = open_out_gen [ Open_append; Open_creat ] 0o644 f in
    output_string oc (Yojson.Basic.to_string j);
    output_char oc '\n';
    close_out oc

let rec seq_json (s : Conditions.sequence) : Yojson.Basic.t =
  let acc = ref [] in
  Conditions.iter (fun st -> acc := step_json st :: !acc) s;
  `List (List.rev !acc)

and step_json (st : Conditions.step) : Yojson.Basic.t =
  let id = `Int st.Conditions.id in
  match st.Conditions.condition with
  | Conditions.Branch (_, a, b) ->
    `Assoc [ ("id", id); ("k", `String "branch"); ("then", seq_json a); ("else", seq_json b) ]
  | Conditions.Either cs ->
    `Assoc [ ("id", id); ("k", `String "either"); ("cases", `List (List.map seq_json cs)) ]
  | Conditions.Type _ | Conditions.Have _ | Conditions.When _ | Conditions.Core _
  | Conditions.Init _ ->
    `Assoc [ ("id", id); ("k", `String "atomic") ]
  | Conditions.State _ | Conditions.Probe _ ->
    `Assoc [ ("id", id); ("k", `String "atomic"); ("aux", `Bool true) ]

let dump_steps () =
  Wpo.iter_on_goals (fun w ->
      try
        let _, (hs, _) = Wpo.compute w in
        Conditions.index (hs, Lang.F.p_true);
        emit
          (`Assoc
             [ ("kind", `String "steps"); ("src", `String name); ("goal", `String (Wpo.get_gid w));
               ("hyps", seq_json hs) ])
      with e ->
        emit
          (`Assoc
             [ ("kind", `String "steps"); ("src", `String name); ("goal", `String (Wpo.get_gid w));
               ("error", `String (Printexc.to_string e)) ]))

let dump_lits () =
  match Sys.getenv_opt "DIFF_D_LITS" with
  | None -> ()
  | Some f ->
    let ic = open_in f in
    let rec loop () =
      match input_line ic with
      | exception End_of_file -> ()
      | lit ->
        let lit = String.trim lit in
        if lit <> "" then begin
          let rollback = Cfloat.configure Cfloat.Real in
          let res =
            try
              match Lang.F.repr (Cfloat.code_lit Ctypes.Float64 0.0 (Some lit)) with
              | Qed.Logic.Kreal q ->
                `Assoc [ ("num", `String (Z.to_string (Q.num q))); ("den", `String (Z.to_string (Q.den q))) ]
              | _ -> `Assoc [ ("other", `Bool true) ]
            with e -> `Assoc [ ("error", `String (Printexc.to_string e)) ]
          in
          rollback ();
          emit (`Assoc [ ("kind", `String "lit"); ("src", `String name); ("lit", `String lit); ("res", res) ])
        end;
        loop ()
    in
    loop ();
    close_in ic

let dump_names () =
  LogicUsage.compute ();
  let rec collect (ga : Cil_types.global_annotation) =
    match ga with
    | Cil_types.Dfun_or_pred (li, _) ->
      let v = li.Cil_types.l_var_info in
      emit
        (`Assoc
           [ ("kind", `String "name"); ("src", `String name); ("acsl", `String v.Cil_types.lv_name);
             ("order", `Int v.Cil_types.lv_id); ("wp", `String (LogicUsage.get_name li)) ])
    | Cil_types.Daxiomatic (_, l, _, _) -> List.iter collect l
    | _ -> ()
  in
  Annotations.iter_global (fun _ ga -> collect ga)

let () =
  Boot.Main.extend (fun () ->
      dump_steps ();
      dump_lits ();
      dump_names ())
