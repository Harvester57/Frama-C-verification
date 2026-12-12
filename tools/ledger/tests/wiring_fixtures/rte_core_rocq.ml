(* Stands for an extracted module: its name ends in _rocq. *)
let api_f2i (x : int) : int option = if x > 0 then Some x else None
let api_probe () : bool = true
