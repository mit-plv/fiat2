(* Checks the generated programs and the original designs: on each example's pinned queries, against the
   answers its Rocq file pins; and on random workloads, against the extracted interpreter running the source *)

let ok = ref true

let report what good =
  if not good then ok := false;
  Printf.printf "%s: %s\n%!" what (if good then "ok" else "MISMATCH")

(* Each example's random workloads, as extracted values, by seed *)
let workloads : (string * (int -> Extracted.value list)) list =
  let module W = Workload.Provider_registry in
  [
    ( "provider_registry",
      fun seed ->
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o = W.generate { W.default with seed; n = Random.State.int rs 30; m = 200; mix; dup = 0.2 } in
        List.map Conv.Provider_registry_source.value_of_query (s @ o) );
    ( "area_registry",
      fun seed ->
        let module W = Workload.Area_registry in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate
            { W.default with seed; n = Random.State.int rs 30; m = 200; mix; per_floor = 3; dup = 0.2 }
        in
        List.map Conv.Area_registry_source.value_of_query (s @ o) );
    ( "informer_cache",
      fun seed ->
        let module W = Workload.Informer_cache in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate
            { W.default with seed; n = Random.State.int rs 30; m = 200; mix; per_ns = 4; moves = 0.2 }
        in
        List.map Conv.Informer_cache_source.value_of_query (s @ o) );
    ( "marker_grid",
      fun seed ->
        let module W = Workload.Marker_grid in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate
            { W.default with seed; n = Random.State.int rs 30; m = 200; mix; per_cell = 3; dup = 0.2 }
        in
        List.map Conv.Marker_grid_source.value_of_query (s @ o) );
    ( "entity_registry",
      fun seed ->
        let module W = Workload.Entity_registry in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate
            {
              W.default with
              seed;
              n = Random.State.int rs 30;
              m = 200;
              mix;
              per_device = 2;
              per_entry = 5;
              per_area = 2;
              miss = 0.2;
            }
        in
        List.map Conv.Entity_registry_source.value_of_query (s @ o) );
    ( "window_store",
      fun seed ->
        let module W = Workload.Window_store in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate { seed; n = Random.State.int rs 30; m = 200; mix; per_start = 2; per_key = 3; dup = 0.2 }
        in
        List.map Conv.Window_store_source.value_of_query (s @ o) );
    ( "delaying_queue",
      fun seed ->
        let module W = Workload.Delaying_queue in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o = W.generate { seed; n = Random.State.int rs 30; m = 200; mix; dup = 0.3; now = 0.1 } in
        List.map Conv.Delaying_queue_source.value_of_query (s @ o) );
    ( "in_flight_requests",
      fun seed ->
        let module W = Workload.In_flight_requests in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate { seed; n = Random.State.int rs 30; m = 200; mix; per_node = 3; miss = 0.2; dup = 0.1 }
        in
        List.map Conv.In_flight_requests_source.value_of_query (s @ o) );
    ( "fuzzy_search",
      fun seed ->
        let module W = Workload.Fuzzy_search in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate { seed; n = Random.State.int rs 30; m = 200; mix; vocab = 20; miss = 0.2; resave = 0.3 }
        in
        List.map Conv.Fuzzy_search_source.value_of_query (s @ o) );
    ( "user_search",
      fun seed ->
        let module W = Workload.User_search in
        let rs = Random.State.make [| seed |] in
        let mix = if seed mod 2 = 0 then W.read_heavy else W.write_heavy in
        let s, o =
          W.generate
            { seed; n = Random.State.int rs 30; m = 200; mix; firsts = 4; lasts = 4; miss = 0.2; dup = 0.1 }
        in
        List.map Conv.User_search_source.value_of_query (s @ o) );
  ]

(* Each example's original design, run on extracted values *)
let baselines : (string * (Extracted.value list -> Extracted.value list)) list =
  let run init step of_v to_v qs =
    let st = init () and out = ref [] in
    List.iter (fun q -> step st (of_v q) (fun a -> out := to_v a :: !out)) qs;
    List.rev !out
  in
  let module P = Conv.Provider_registry_source in
  let module A = Conv.Area_registry_source in
  let module I = Conv.Informer_cache_source in
  let module G = Conv.Marker_grid_source in
  let module E = Conv.Entity_registry_source in
  let module S = Conv.Window_store_source in
  let module Q = Conv.Delaying_queue_source in
  let module F = Conv.In_flight_requests_source in
  let module Z = Conv.Fuzzy_search_source in
  let module U = Conv.User_search_source in
  [
    ( "provider_registry",
      run Baseline.Provider_registry.init Baseline.Provider_registry.step P.query_of_value P.value_of_answer
    );
    ( "area_registry",
      run Baseline.Area_registry.init Baseline.Area_registry.step A.query_of_value A.value_of_answer );
    ( "informer_cache",
      run Baseline.Informer_cache.init Baseline.Informer_cache.step I.query_of_value I.value_of_answer );
    ("marker_grid", run Baseline.Marker_grid.init Baseline.Marker_grid.step G.query_of_value G.value_of_answer);
    ( "entity_registry",
      run Baseline.Entity_registry.init Baseline.Entity_registry.step E.query_of_value E.value_of_answer );
    ( "window_store",
      run Baseline.Window_store.init Baseline.Window_store.step S.query_of_value S.value_of_answer );
    ( "delaying_queue",
      run Baseline.Delaying_queue.init Baseline.Delaying_queue.step Q.query_of_value Q.value_of_answer );
    ( "in_flight_requests",
      run Baseline.In_flight_requests.init Baseline.In_flight_requests.step F.query_of_value F.value_of_answer
    );
    ( "fuzzy_search",
      run Baseline.Fuzzy_search.init Baseline.Fuzzy_search.step Z.query_of_value Z.value_of_answer );
    ("user_search", run Baseline.User_search.init Baseline.User_search.step U.query_of_value U.value_of_answer);
  ]

let seeds = List.init 20 (fun i -> i + 1)

let () =
  List.iter
    (fun (ex : Extracted.example) ->
      let _, source, target = List.find (fun (n, _, _) -> n = ex.name) Conv.Programs.all in
      report (ex.name ^ " pinned source") (source ex.queries = ex.expected);
      report (ex.name ^ " pinned target") (target ex.queries = ex.expected);
      let baseline = List.assoc_opt ex.name baselines in
      Option.iter (fun b -> report (ex.name ^ " pinned baseline") (b ex.queries = ex.expected)) baseline;
      match List.assoc_opt ex.name workloads with
      | None -> ()
      | Some gen ->
          let agree =
            List.for_all
              (fun seed ->
                let qs = gen seed in
                let reference = Extracted.outputs ex.source qs in
                Extracted.outputs ex.target qs = reference
                && source qs = reference
                && target qs = reference
                && Option.fold ~none:true ~some:(fun b -> b qs = reference) baseline)
              seeds
          in
          report (Printf.sprintf "%s random (%d workloads)" ex.name (List.length seeds)) agree)
    Extracted.examples;
  exit (if !ok then 0 else 1)
