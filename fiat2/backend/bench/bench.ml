(* Times each example's programs (source, compiled target, original design) on the same random workloads,
   the setup phase (filling the table) and the operations phase separately. At each table size, after one
   untimed run of each program, it samples each program on workloads of successive seeds until the 95%
   confidence intervals of both phases' means are within a fraction of the means, or a cap is reached; then it
   adds -step to the size (or doubles it if -step is 0), dropping the programs a run of which exceeded the time
   limit. Writes one CSV row per sample. *)

(* One run of a program on a workload: the seconds its setup and its operations took, and its answer count *)
type run = unit -> float * float * int

let timed init step setup ops : run =
 fun () ->
  let st = init () and answers = ref 0 in
  let emit _ = incr answers in
  Gc.compact ();
  let t0 = Unix.gettimeofday () in
  List.iter (fun q -> step st q emit) setup;
  let t1 = Unix.gettimeofday () in
  List.iter (fun q -> step st q emit) ops;
  let t2 = Unix.gettimeofday () in
  (t1 -. t0, t2 -. t1, !answers)

(* The mix -mix names: a scenario mix, read or write, or the mix at a read share in percent *)
let pick read write at = function "read" -> read | "write" -> write | r -> at (int_of_string r)

(* Each example's programs on a workload of the given mix, group size (0 for the example's default), seed, size
   and length, generated untimed, with the group size used: the areas on a floor, the objects in a namespace *)
let examples : (string * (string -> int -> int -> int -> int -> int * (string * run) list)) list =
  [
    ( "provider_registry",
      fun mix _ seed n m ->
        let module W = Workload.Provider_registry in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let setup, ops = W.generate { W.default with seed; n; m; mix } in
        ( 0,
          [
            ( "source",
              timed Generated.Provider_registry_source.init Generated.Provider_registry_source.step setup ops
            );
            ( "target",
              timed Generated.Provider_registry_target.init Generated.Provider_registry_target.step setup ops
            );
            ("baseline", timed Baseline.Provider_registry.init Baseline.Provider_registry.step setup ops);
          ] ) );
    ( "area_registry",
      fun mix group seed n m ->
        let module W = Workload.Area_registry in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let per_floor = if group > 0 then group else W.default.per_floor in
        let setup, ops = W.generate { W.default with seed; n; m; mix; per_floor } in
        ( per_floor,
          [
            ("source", timed Generated.Area_registry_source.init Generated.Area_registry_source.step setup ops);
            ("target", timed Generated.Area_registry_target.init Generated.Area_registry_target.step setup ops);
            ("baseline", timed Baseline.Area_registry.init Baseline.Area_registry.step setup ops);
          ] ) );
    ( "informer_cache",
      fun mix group seed n m ->
        let module W = Workload.Informer_cache in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let per_ns = if group > 0 then group else W.default.per_ns in
        let setup, ops = W.generate { W.default with seed; n; m; mix; per_ns } in
        ( per_ns,
          [
            ( "source",
              timed Generated.Informer_cache_source.init Generated.Informer_cache_source.step setup ops );
            ( "target",
              timed Generated.Informer_cache_target.init Generated.Informer_cache_target.step setup ops );
            ("baseline", timed Baseline.Informer_cache.init Baseline.Informer_cache.step setup ops);
          ] ) );
    ( "marker_grid",
      fun mix group seed n m ->
        let module W = Workload.Marker_grid in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let per_cell = if group > 0 then group else W.default.per_cell in
        let setup, ops = W.generate { W.default with seed; n; m; mix; per_cell } in
        ( per_cell,
          [
            ("source", timed Generated.Marker_grid_source.init Generated.Marker_grid_source.step setup ops);
            ("target", timed Generated.Marker_grid_target.init Generated.Marker_grid_target.step setup ops);
            ("baseline", timed Baseline.Marker_grid.init Baseline.Marker_grid.step setup ops);
          ] ) );
    ( "entity_registry",
      fun mix group seed n m ->
        let module W = Workload.Entity_registry in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let per_device = if group > 0 then group else W.default.per_device in
        let setup, ops = W.generate { W.default with seed; n; m; mix; per_device } in
        ( per_device,
          [
            ( "source",
              timed Generated.Entity_registry_source.init Generated.Entity_registry_source.step setup ops );
            ( "target",
              timed Generated.Entity_registry_target.init Generated.Entity_registry_target.step setup ops );
            ("baseline", timed Baseline.Entity_registry.init Baseline.Entity_registry.step setup ops);
          ] ) );
    ( "window_store",
      fun mix group seed n m ->
        let module W = Workload.Window_store in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let per_start = if group > 0 then group else W.default.per_start in
        let setup, ops = W.generate { W.default with seed; n; m; mix; per_start } in
        ( per_start,
          [
            ("source", timed Generated.Window_store_source.init Generated.Window_store_source.step setup ops);
            ("target", timed Generated.Window_store_target.init Generated.Window_store_target.step setup ops);
            ("baseline", timed Baseline.Window_store.init Baseline.Window_store.step setup ops);
          ] ) );
    ( "delaying_queue",
      fun mix _ seed n m ->
        let module W = Workload.Delaying_queue in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let setup, ops = W.generate { W.default with seed; n; m; mix } in
        ( 0,
          [
            ( "source",
              timed Generated.Delaying_queue_source.init Generated.Delaying_queue_source.step setup ops );
            ( "target",
              timed Generated.Delaying_queue_target.init Generated.Delaying_queue_target.step setup ops );
            ("baseline", timed Baseline.Delaying_queue.init Baseline.Delaying_queue.step setup ops);
          ] ) );
    ( "in_flight_requests",
      fun mix group seed n m ->
        let module W = Workload.In_flight_requests in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let per_node = if group > 0 then group else W.default.per_node in
        let setup, ops = W.generate { W.default with seed; n; m; mix; per_node } in
        ( per_node,
          [
            ( "source",
              timed Generated.In_flight_requests_source.init Generated.In_flight_requests_source.step setup
                ops );
            ( "target",
              timed Generated.In_flight_requests_target.init Generated.In_flight_requests_target.step setup
                ops );
            ("baseline", timed Baseline.In_flight_requests.init Baseline.In_flight_requests.step setup ops);
          ] ) );
    ( "fuzzy_search",
      fun mix group seed n m ->
        let module W = Workload.Fuzzy_search in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let vocab = if group > 0 then group else W.default.vocab in
        let setup, ops = W.generate { W.default with seed; n; m; mix; vocab } in
        ( vocab,
          [
            ("source", timed Generated.Fuzzy_search_source.init Generated.Fuzzy_search_source.step setup ops);
            ("target", timed Generated.Fuzzy_search_target.init Generated.Fuzzy_search_target.step setup ops);
            ("baseline", timed Baseline.Fuzzy_search.init Baseline.Fuzzy_search.step setup ops);
          ] ) );
    ( "user_search",
      fun mix _ seed n m ->
        let module W = Workload.User_search in
        let mix = pick W.read_heavy W.write_heavy W.at_read_share mix in
        let setup, ops = W.generate { W.default with seed; n; m; mix } in
        ( 0,
          [
            ("source", timed Generated.User_search_source.init Generated.User_search_source.step setup ops);
            ("target", timed Generated.User_search_target.init Generated.User_search_target.step setup ops);
            ("baseline", timed Baseline.User_search.init Baseline.User_search.step setup ops);
          ] ) );
  ]

(* A sample: the run repeated on its workload until it has taken batch seconds in all, averaged, with the
   number of runs, so that short runs are not lost in the timer's resolution *)
let sample batch (r : run) =
  let rec go k s o =
    let s', o', a = r () in
    let s = s +. s' and o = o +. o' in
    if s +. o >= batch then (k, s /. float k, o /. float k, a) else go (k + 1) s o
  in
  go 1 0. 0.

(* Two-sided 95% quantiles of Student's t, by degrees of freedom *)
let t95 =
  [|
    nan;
    12.71;
    4.303;
    3.182;
    2.776;
    2.571;
    2.447;
    2.365;
    2.306;
    2.262;
    2.228;
    2.201;
    2.179;
    2.160;
    2.145;
    2.131;
    2.120;
    2.110;
    2.101;
    2.093;
    2.086;
    2.080;
    2.074;
    2.069;
    2.064;
    2.060;
    2.056;
    2.052;
    2.048;
    2.045;
    2.042;
  |]

(* The mean of the samples and the half-width of its 95% confidence interval *)
let mean_ci xs =
  let k = List.length xs in
  let fk = float k in
  let mean = List.fold_left ( +. ) 0. xs /. fk in
  if k < 2 then (mean, infinity)
  else
    let var = List.fold_left (fun a x -> a +. ((x -. mean) ** 2.)) 0. xs /. (fk -. 1.) in
    let t = if k - 1 < Array.length t95 then t95.(k - 1) else 1.96 in
    (mean, t *. sqrt (var /. fk))

(* A program's samples at the current size *)
type acc = {
  name : string;
  mutable setups : float list;
  mutable opss : float list;
  mutable spent : float;
  mutable over : bool;
  mutable finished : bool;
}

let () =
  let example = ref "provider_registry" and mix = ref "read" and seed = ref 1 and m = ref 10000 in
  let n0 = ref 1000 and n_max = ref 12_000 and limit = ref 60. and batch = ref 0.01 in
  let rel = ref 0.05 and min_samples = ref 5 and max_samples = ref 30 and budget = ref 60. in
  let group = ref 0 and only = ref "" and step = ref 1000 in
  Arg.parse
    [
      ("-example", Arg.Set_string example, " example name");
      ("-mix", Arg.Set_string mix, " read or write, the scenario mixes, or a read share in percent");
      ("-seed", Arg.Set_int seed, " seed of the first sample at each size");
      ("-m", Arg.Set_int m, " operations after the setup");
      ("-n0", Arg.Set_int n0, " first table size");
      ("-nmax", Arg.Set_int n_max, " largest table size");
      ("-step", Arg.Set_int step, " added to the table size after each size (0: the size doubles)");
      ("-limit", Arg.Set_float limit, " seconds of a run after which a program stops growing");
      ("-batch", Arg.Set_float batch, " seconds a sample repeats a short run for");
      ("-rel", Arg.Set_float rel, " confidence half-width, as a fraction of the mean, at which sampling stops");
      ("-min", Arg.Set_int min_samples, " fewest samples for that test");
      ("-max", Arg.Set_int max_samples, " most samples per program and size");
      ("-budget", Arg.Set_float budget, " seconds per program and size after which sampling stops");
      ("-group", Arg.Set_int group, " group size, e.g. objects per namespace (default: the example's)");
      ("-programs", Arg.Set_string only, " the programs to time, comma-separated (default: all)");
    ]
    (fun _ -> ())
    "bench [options]: CSV on stdout, progress on stderr";
  let programs = List.assoc !example examples !mix !group in
  print_endline "example,mix,group,program,n,m,sample,seed,runs,setup_s,ops_s,answers";
  (* The programs still growing *)
  let all = List.map fst (snd (programs 0 0 0)) in
  let active = ref (if !only = "" then all else String.split_on_char ',' !only) and n = ref !n0 in
  List.iter (fun p -> if not (List.mem p all) then failwith ("no program " ^ p)) !active;
  while !active <> [] && !n <= !n_max do
    let accs =
      List.map
        (fun p -> { name = p; setups = []; opss = []; spent = 0.; over = false; finished = false })
        !active
    in
    (* One untimed run of each program first: the first run after starting or changing size grows the heap,
       and so does more GC work than the runs after it *)
    let _, runs = programs !seed !n !m in
    List.iter (fun (p, r) -> if List.mem p !active then ignore (r ())) runs;
    let i = ref 0 in
    while List.exists (fun a -> not a.finished) accs do
      let g, runs = programs (!seed + !i) !n !m in
      List.iter
        (fun (p, r) ->
          match List.find_opt (fun a -> a.name = p && not a.finished) accs with
          | None -> ()
          | Some a ->
              let t0 = Unix.gettimeofday () in
              let runs, s, o, ans = sample !batch r in
              a.spent <- a.spent +. (Unix.gettimeofday () -. t0);
              a.setups <- s :: a.setups;
              a.opss <- o :: a.opss;
              Printf.printf "%s,%s,%d,%s,%d,%d,%d,%d,%d,%.6g,%.6g,%d\n%!" !example !mix g p !n !m !i
                (!seed + !i) runs s o ans;
              Printf.eprintf "%s n=%d sample %d: setup %.3gs, ops %.3gs\n%!" p !n !i s o;
              let k = List.length a.setups in
              let tight xs =
                let mean, h = mean_ci xs in
                h <= !rel *. mean
              in
              a.over <- s +. o > !limit;
              a.finished <-
                a.over || k >= !max_samples || a.spent >= !budget
                || (k >= !min_samples && tight a.setups && tight a.opss))
        runs;
      incr i
    done;
    List.iter
      (fun a ->
        let pct xs =
          let mean, h = mean_ci xs in
          Printf.sprintf "%.3gs ± %.1f%%" mean (100. *. h /. mean)
        in
        Printf.eprintf "== %s n=%d: %d samples, setup %s, ops %s\n%!" a.name !n (List.length a.setups)
          (pct a.setups) (pct a.opss))
      accs;
    active := List.filter (fun p -> not (List.exists (fun a -> a.name = p && a.over) accs)) !active;
    n := if !step > 0 then !n + !step else 2 * !n
  done
