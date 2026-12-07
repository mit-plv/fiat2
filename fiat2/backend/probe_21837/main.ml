let time init step setup ops =
  let best = ref infinity in
  for _ = 1 to 5 do
    let st = init () in
    List.iter (fun q -> step st q ignore) setup;
    Gc.compact ();
    let t0 = Unix.gettimeofday () in
    List.iter (fun q -> step st q ignore) ops;
    best := min !best (Unix.gettimeofday () -. t0)
  done;
  !best
let () =
  let module W = Workload.Fuzzy_search in
  List.iter (fun (n, vocab) ->
  let setup, ops = W.generate { W.default with n; m = 5000; mix = W.write_heavy; vocab } in
  Printf.printf "n = %d, vocab %d\n" n vocab;
  List.iter (fun op ->
    let o = List.filter (fun (_, o', _, _) -> o' = op) ops in
    let t = time Generated.Fuzzy_search_target.init Generated.Fuzzy_search_target.step setup o in
    let b = time Baseline.Fuzzy_search.init Baseline.Fuzzy_search.step setup o in
    Printf.printf "  %-8s %5d  target %8.2f us/op  baseline %8.2f us/op\n%!" op (List.length o) (1e6 *. t /. float (List.length o)) (1e6 *. b /. float (List.length o)))
    [ "search"; "save"; "remove" ]) [(2000, 1000); (100000, 1000); (100000, 50000)]
