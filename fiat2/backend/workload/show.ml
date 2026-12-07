(* Prints an example's workload's operation counts and answers, and whether the source and target answer it
   alike. Usage: show <example> [n] [m] [seed] *)

let answers (init, step) qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st q (fun a -> out := a :: !out)) qs;
  List.rev !out

let count f l = List.length (List.filter f l)

let ops op_of names l =
  List.iter (fun o -> Printf.printf "%-13s %d\n" o (count (fun q -> op_of q = o) l)) names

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
        ops
          (fun (_, _, _, o) -> o)
          [ "by_id"; "by_name"; "by_floor"; "create"; "update"; "delete"; "floor_removed" ]
          o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.Area_registry_target.(init, step) qs in
        let ids =
          List.filter_map
            (fun (_, ids, _) -> if S.S0.is_empty ids then None else Some (S.S0.cardinal ids))
            src
        in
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
    ( "informer_cache",
      fun n m seed ->
        let module W = Workload.Informer_cache in
        let module S = Generated.Informer_cache_source in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, _, _, o) -> o) [ "get"; "by_namespace"; "count"; "update"; "delete" ] o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.Informer_cache_target.(init, step) qs in
        let listed =
          List.filter_map (fun (_, b, _) -> if S.M0.is_empty b then None else Some (S.M0.cardinal b)) src
        in
        Printf.printf
          "answers %d: %d rows found, %d namespaces listed averaging %.1f objects, counts averaging %.1f\n"
          (List.length src)
          (count (fun (_, _, r) -> r <> None) src)
          (List.length listed)
          (float (List.fold_left ( + ) 0 listed) /. float (max 1 (List.length listed)))
          (let cs = List.filter_map (fun (c, _, _) -> if c > 0 then Some c else None) src in
           float (List.fold_left ( + ) 0 cs) /. float (max 1 (List.length cs)));
        List.for_all2
          (fun (c, b, r) (c', b', r') ->
            c = c' && r = r' && S.M0.bindings b = Generated.Informer_cache_target.M0.bindings b')
          src tgt );
    ( "marker_grid",
      fun n m seed ->
        let module W = Workload.Marker_grid in
        let module S = Generated.Marker_grid_source in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, o, _, _) -> o) [ "near"; "add"; "remove"; "move" ] o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.Marker_grid_target.(init, step) qs in
        Printf.printf "answers %d: %d empty, %d with ties\n" (List.length src) (count S.M0.is_empty src)
          (count (fun b -> S.M0.cardinal b > 1) src);
        List.for_all2 (fun b b' -> S.M0.bindings b = Generated.Marker_grid_target.M0.bindings b') src tgt );
    ( "entity_registry",
      fun n m seed ->
        let module W = Workload.Entity_registry in
        let module S = Generated.Entity_registry_source in
        let module T = Generated.Entity_registry_target in
        let setup, o = W.generate { W.default with n; m; seed } in
        let op (_, _, _, _, _, _, _, _, o, _, _) = o in
        ops op
          [
            "by_entity_id";
            "by_triple";
            "by_config_entry";
            "by_device";
            "by_area";
            "target_area";
            "create";
            "update";
            "remove";
            "add_device";
            "move_device";
            "device_removed";
            "area_removed";
            "add_config_entry";
            "remove_config_entry";
          ]
          o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers T.(init, step) qs in
        let sizes =
          List.filter_map
            (fun (_, _, ids, _) -> if S.S0.is_empty ids then None else Some (S.S0.cardinal ids))
            src
        in
        Printf.printf "answers %d: %d errors, %d ids, %d rows, %d nonempty id sets averaging %.1f, %d empty\n"
          (List.length src)
          (count (fun (e, _, _, _) -> e <> None) src)
          (count (fun (_, i, _, _) -> i <> None) src)
          (count (fun (_, _, _, r) -> r <> None) src)
          (List.length sizes)
          (float (List.fold_left ( + ) 0 sizes) /. float (max 1 (List.length sizes)))
          (count (fun (e, i, ids, r) -> e = None && i = None && r = None && S.S0.is_empty ids) src);
        List.for_all2
          (fun (e, i, ids, r) (e', i', ids', r') ->
            e = e' && i = i' && r = r' && S.S0.elements ids = T.S0.elements ids')
          src tgt );
    ( "window_store",
      fun n m seed ->
        let module W = Workload.Window_store in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, _, _, o, _, _, _) -> o) [ "put"; "fetch"; "fetch_all"; "expire" ] o;
        let qs = setup @ o in
        let src = answers Generated.Window_store_source.(init, step) qs in
        let tgt = answers Generated.Window_store_target.(init, step) qs in
        let sizes = List.map List.length src in
        Printf.printf "answers %d: averaging %.1f records, %d empty\n" (List.length src)
          (float (List.fold_left ( + ) 0 sizes) /. float (max 1 (List.length sizes)))
          (count (( = ) 0) sizes);
        src = tgt );
    ( "delaying_queue",
      fun n m seed ->
        let module W = Workload.Delaying_queue in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, _, _, o) -> o) [ "add_after"; "tick" ] o;
        let qs = setup @ o in
        let src = answers Generated.Delaying_queue_source.(init, step) qs in
        let tgt = answers Generated.Delaying_queue_target.(init, step) qs in
        let sizes = List.map (fun (_, r) -> List.length r) src in
        Printf.printf "answers %d: averaging %.1f ready, %d with none waiting\n" (List.length src)
          (float (List.fold_left ( + ) 0 sizes) /. float (max 1 (List.length sizes)))
          (count (fun (n, _) -> n = None) src);
        src = tgt );
    ( "in_flight_requests",
      fun n m seed ->
        let module W = Workload.In_flight_requests in
        let module S = Generated.In_flight_requests_source in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops
          (fun (_, _, _, o, _) -> o)
          [
            "add";
            "complete_next";
            "complete_last_sent";
            "last_sent";
            "clear_all";
            "count_node";
            "count";
            "can_send_more";
            "timed_out";
          ]
          o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.In_flight_requests_target.(init, step) qs in
        let nodes =
          List.filter_map
            (fun (_, _, _, _, _, ns, _) -> if S.S0.is_empty ns then None else Some (S.S0.cardinal ns))
            src
        in
        Printf.printf "answers %d: %d errors, %d timeout reads with nodes, averaging %.1f\n" (List.length src)
          (count (fun (_, _, _, e, _, _, _) -> e <> None) src)
          (List.length nodes)
          (float (List.fold_left ( + ) 0 nodes) /. float (max 1 (List.length nodes)));
        List.for_all2
          (fun (a, b, c, d, e, ns, f) (a', b', c', d', e', ns', f') ->
            (a, b, c, d, e, f) = (a', b', c', d', e', f')
            && S.S0.elements ns = Generated.In_flight_requests_target.S0.elements ns')
          src tgt );
    ( "fuzzy_search",
      fun n m seed ->
        let module W = Workload.Fuzzy_search in
        let module S = Generated.Fuzzy_search_source in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, o, _, _) -> o) [ "search"; "save"; "remove" ] o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.Fuzzy_search_target.(init, step) qs in
        let sizes = List.map S.S0.cardinal src in
        Printf.printf "answers %d: averaging %.1f entries, %d empty\n" (List.length src)
          (float (List.fold_left ( + ) 0 sizes) /. float (max 1 (List.length sizes)))
          (count (( = ) 0) sizes);
        List.for_all2 (fun a b -> S.S0.elements a = Generated.Fuzzy_search_target.S0.elements b) src tgt );
    ( "user_search",
      fun n m seed ->
        let module W = Workload.User_search in
        let module S = Generated.User_search_source in
        let setup, o = W.generate { W.default with n; m; seed } in
        ops (fun (_, _, o, _) -> o) [ "suggest"; "find"; "add"; "remove" ] o;
        let qs = setup @ o in
        let src = answers S.(init, step) qs in
        let tgt = answers Generated.User_search_target.(init, step) qs in
        let sizes = List.filter_map (fun (r, s) -> if r = None then Some (S.S0.cardinal s) else None) src in
        Printf.printf "answers %d: %d found, suggestions averaging %.1f users\n" (List.length src)
          (count (fun (r, _) -> r <> None) src)
          (float (List.fold_left ( + ) 0 sizes) /. float (max 1 (List.length sizes)));
        List.for_all2
          (fun (r, s) (r', s') -> r = r' && S.S0.elements s = Generated.User_search_target.S0.elements s')
          src tgt );
  ]

let () =
  let arg i d = if Array.length Sys.argv > i then int_of_string Sys.argv.(i) else d in
  let run = List.assoc Sys.argv.(1) examples in
  Printf.printf "source and target agree: %b\n" (run (arg 2 1000) (arg 3 10000) (arg 4 0))
