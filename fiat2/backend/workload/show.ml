(* Prints an example's workload's operation counts and answers, and whether the source and target answer it
   alike. Usage: show <example> [n] [m] [seed] *)

let answers (init, step) qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st q (fun a -> out := a :: !out)) qs;
  List.rev !out

let count f l = List.length (List.filter f l)
let ops op_of names l = List.iter (fun o -> Printf.printf "%-13s %d\n" o (count (fun q -> op_of q = o) l)) names

let examples =
  [
    ( "provider_registry",
      fun n m seed ->
        let module W = Workload.Provider_registry in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, _, _, o) -> o) [ "by_id"; "by_alias"; "add"; "rename"; "remove" ] o;
        let qs = setup @ o in
        let src = answers Generated.Provider_registry_source.(init, step) qs in
        let tgt = answers Generated.Provider_registry_target.(init, step) qs in
        Printf.printf "answers %d: %d errors, %d found, %d not found\n" (List.length tgt)
          (count (fun (e, _) -> e <> None) tgt)
          (count (fun (_, r) -> r <> None) tgt)
          (count (fun (e, r) -> e = None && r = None) tgt);
        src = tgt );
    ( "area_registry",
      fun n m seed ->
        let module W = Workload.Area_registry in
        let module S = Generated.Area_registry_source in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, _, _, o) -> o) [ "by_id"; "by_name"; "by_floor"; "create"; "update"; "delete"; "floor_removed" ] o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.Area_registry_target.(init, step) qs in
        let ids = List.filter_map (fun (_, ids, _) -> if S.S0.is_empty ids then None else Some (S.S0.cardinal ids)) src in
        Printf.printf "answers %d: %d errors, %d rows found, %d floors found averaging %.1f ids, %d empty\n"
          (List.length src)
          (count (fun (e, _, _) -> e <> None) src)
          (count (fun (_, _, r) -> r <> None) src)
          (List.length ids)
          (float (List.fold_left ( + ) 0 ids) /. float (max 1 (List.length ids)))
          (count (fun (e, ids, r) -> e = None && r = None && S.S0.is_empty ids) src);
        List.for_all2
          (fun (e, ids, r) (e', ids', r') ->
            e = e' && r = r' && S.S0.elements ids = Generated.Area_registry_target.S0.elements ids')
          src tgt );
  ]

let () =
  let arg i d = if Array.length Sys.argv > i then int_of_string Sys.argv.(i) else d in
  let run = List.assoc Sys.argv.(1) examples in
  Printf.printf "source and target agree: %b\n" (run (arg 2 1000) (arg 3 10000) (arg 4 0))
