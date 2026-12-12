type digraph = { dg_nodes : int list; dg_edges : (int * int) list }

let api_cg_nb_calls (g : digraph) : int = List.length g.dg_edges
let api_cg_service_roots (g : digraph) (roots : int list) : int list = List.filter (fun r -> List.mem r g.dg_nodes) roots
