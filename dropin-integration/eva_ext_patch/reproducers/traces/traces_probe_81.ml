open Frama_c_kernel

let rec cur_node_and_graph = function
  | Eva__Traces_domain.Base (c, g) -> (c, g)
  | Eva__Traces_domain.OpenLoop (_, _, _, c, g, _) -> (c, g)
  | Eva__Traces_domain.UnrollLoop (_, l) -> cur_node_and_graph l

let () =
  Boot.Main.extend (fun () ->
    let module TD = Eva__Traces_domain in
    let module D = TD.D in
    Eva__Analysis.compute ();
    let kf, _ = Globals.entry_point () in
    let ret = Kernel_function.find_return kf in
    let back_joins = ref 0 in
    let upstream_ok = ref 0 in
    (match D.Store.get_state (Eva__Domain_store.Before ret) with
     | `Value st ->
       let (_, g) = cur_node_and_graph (TD.current st) in
       TD.Graph.iter (fun src edges ->
         List.iter (fun e ->
           match e.TD.edge_trans with
           | TD.Msg "join" when TD.Node.compare src e.TD.edge_dst > 0 ->
             incr back_joins;
             (* Upstream Graph.epsilon_path guards recursion on Node.compare current stop <= 0,
                so any backward join edge (src > dst) fails upstream reachability. *)
             if TD.Node.compare src e.TD.edge_dst <= 0 then incr upstream_ok
           | _ -> ()
         ) edges
       ) g
     | _ -> ());
    Printf.printf "PROBE_81 BACK_JOINS=%d EPS_OK=%d EPS_FAIL=%d\n%!"
      !back_joins !upstream_ok (!back_joins - !upstream_ok))
