(* Part C, model side: runs every seeded program (partc_corpus.ml, written by
   seeded_programs.py) through the extracted EvaGlue_core concrete model and
   prints one JSON object per program:
     cv_status          cvalue's status for !\dangling(&x) at the READ
                        (api_cv_status over api_run_c)
     in_class           x is in an equality class (api_in_class over api_run_eq)
     upstream_emitted   evaluation not Bottom, upstream coop_eval (Alarmset.none)
     upstream_status    status of !\dangling(&x) in the emitted alarms
     verified_emitted / verified_status: the same with the verified coop
                        (Alarmset.all).
   A dangling alarm is "reported" when the evaluation is emitted and the status
   is not True. *)

open Eva_glue_core_rocq

let st = function STrue -> "True" | SFalse -> "False" | SUnknown -> "Unknown"

let () =
  List.iter
    (fun (name, prog, init, x) ->
      let s = api_run_c prog init and e = api_run_eq prog [] in
      let ue, ua = api_read_alarms_upstream s e x in
      let ve, va = api_read_alarms s e x in
      let d = api_dangling x in
      Printf.printf
        "{\"name\": \"%s\", \"paths\": %d, \"cv_status\": \"%s\", \"in_class\": %b, \"upstream_emitted\": %b, \"upstream_status\": \"%s\", \"verified_emitted\": %b, \"verified_status\": \"%s\"}\n"
        name (List.length s) (st (api_cv_status s x)) (api_in_class e x) ue (st (api_find d ua)) ve
        (st (api_find d va)))
    Partc_corpus.programs
