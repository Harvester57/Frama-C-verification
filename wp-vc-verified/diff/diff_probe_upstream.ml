(* Part D: in-process probe of live Frama-C WP (frama-c-wp.core), loaded
   with -load-module.  Writes JSON to $DIFF_UPSTREAM_OUT:
   - qed_div: Qed's constant folding of integer [/] and [%] (Lang.F.e_div /
     e_mod) on a grid; compared by diff_driver.py with the model's
     [binop_sem] (C99 truncated division) from Part E.
   - cnf: WpTac.e_cnf / e_dnf checked against truth tables on random
     propositional formulas (fixed seed) and on [p xor q] itself (issue
     #233: the CNF of xor loses the clause [not p or not q]). *)

open Frama_c_kernel
open Wp
module F = Lang.F

let out_file = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json"

let int_of_term t =
  match F.repr t with Qed.Logic.Kint z -> Some (Z.to_string z) | _ -> None

let qed_div () =
  let buf = Buffer.create 4096 and first = ref true in
  for a = -12 to 12 do
    for b = -5 to 5 do
      if b <> 0 then begin
        let q = int_of_term (F.e_div (F.e_int a) (F.e_int b))
        and r = int_of_term (F.e_mod (F.e_int a) (F.e_int b)) in
        let s = function Some v -> "\"" ^ v ^ "\"" | None -> "null" in
        if not !first then Buffer.add_char buf ',';
        first := false;
        Buffer.add_string buf (Printf.sprintf "[%d,%d,%s,%s]" a b (s q) (s r))
      end
    done
  done;
  Buffer.contents buf

let cnf () =
  Random.init 42;
  let vs = List.init 4 (fun i -> Lang.freshvar ~basename:(Printf.sprintf "p%d" i) Lang.t_prop) in
  let atoms = List.map F.e_var vs in
  let rec gen d =
    if d = 0 || Random.int 4 = 0 then List.nth atoms (Random.int 4)
    else
      let a = gen (d - 1) and b = gen (d - 1) in
      match Random.int 7 with
      | 0 -> F.e_and [ a; b ]
      | 1 -> F.e_or [ a; b ]
      | 2 -> F.e_not a
      | 3 -> F.e_imply [ a ] b
      | 4 -> F.e_eq a b
      | 5 -> F.e_neq a b
      | _ -> F.e_if a b (gen (d - 1))
  in
  let eval e assign =
    let f t =
      match F.repr t with
      | Qed.Logic.Fvar x -> List.assq x assign
      | _ -> raise Not_found
    in
    match F.repr (Lang.e_subst f e) with
    | Qed.Logic.True -> Some true
    | Qed.Logic.False -> Some false
    | _ -> None
  in
  let assigns =
    List.init 16 (fun k ->
        List.mapi (fun i v -> (v, if (k lsr i) land 1 = 1 then F.e_true else F.e_false)) vs)
  in
  let mism nf e =
    List.fold_left
      (fun acc a ->
        match (eval e a, eval (nf e) a) with
        | Some x, Some y when x <> y -> acc + 1
        | _ -> acc
        | exception _ -> acc)
      0 assigns
  in
  let formulas = List.init 3000 (fun _ -> gen 4) in
  let count nf = List.fold_left (fun acc e -> acc + mism nf e) 0 formulas in
  let e_cnf e = WpTac.e_cnf e and e_dnf e = WpTac.e_dnf e in
  let cnf_bad = count e_cnf and dnf_bad = count e_dnf in
  let x = List.nth atoms 0 and y = List.nth atoms 1 in
  let xor = F.e_neq x y in
  let xor_cnf_bad = mism e_cnf xor and xor_dnf_bad = mism e_dnf xor in
  Printf.sprintf
    "{\"formulas\":3000,\"assignments_each\":16,\"cnf_mismatches\":%d,\"dnf_mismatches\":%d,\"xor_cnf_mismatches\":%d,\"xor_dnf_mismatches\":%d}"
    cnf_bad dnf_bad xor_cnf_bad xor_dnf_bad

let () =
  Boot.Main.extend (fun () ->
      Lang.local ~pool:(Lang.new_pool ()) (fun () ->
          let d = qed_div () in
          let c = cnf () in
          let oc = open_out out_file in
          Printf.fprintf oc "{\"qed_div\":[%s],\"cnf\":%s}\n" d c;
          close_out oc;
          Printf.printf "[diff-D] live Qed folding grid and WpTac CNF/DNF truth tables written to %s\n" out_file)
        ())
