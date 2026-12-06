(* Prints a workload's operation counts and answers, and whether the source and target answer it alike *)

module W = Workload.Provider_registry

let answers (init, step) qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st q (fun a -> out := a :: !out)) qs;
  List.rev !out

let () =
  let arg i d = if Array.length Sys.argv > i then int_of_string Sys.argv.(i) else d in
  let p = { W.default with n = arg 1 W.default.n; m = arg 2 W.default.m; seed = arg 3 W.default.seed } in
  let setup, ops = W.generate p in
  let count f l = List.length (List.filter f l) in
  List.iter
    (fun op -> Printf.printf "%-9s %d\n" op (count (fun (_, _, _, o) -> o = op) ops))
    [ "by_id"; "by_alias"; "add"; "rename"; "remove" ];
  let qs = setup @ ops in
  let src = answers Generated.Provider_registry_source.(init, step) qs in
  let tgt = answers Generated.Provider_registry_target.(init, step) qs in
  Printf.printf "answers %d: %d errors, %d found, %d not found\n" (List.length tgt)
    (count (fun (e, _) -> e <> None) tgt)
    (count (fun (_, r) -> r <> None) tgt)
    (count (fun (e, r) -> e = None && r = None) tgt);
  Printf.printf "source and target agree: %b\n" (src = tgt)
