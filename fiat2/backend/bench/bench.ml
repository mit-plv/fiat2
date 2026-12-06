(* Times each example's programs (source, compiled target, original design) on the same random workloads,
   the setup phase (filling the table) and the operations phase separately, doubling the table size until a
   run of a program exceeds the time limit. Writes one CSV row per program, size and repetition. *)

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

(* Each example's programs on a workload of the given mix, seed, size and length, generated untimed *)
let examples : (string * (string -> int -> int -> int -> (string * run) list)) list =
  [
    ( "provider_registry",
      fun mix seed n m ->
        let module W = Workload.Provider_registry in
        let mix = match mix with "read" -> W.read_heavy | "write" -> W.write_heavy | _ -> failwith "mix" in
        let setup, ops = W.generate { W.default with seed; n; m; mix } in
        [
          ( "source",
            timed Generated.Provider_registry_source.init Generated.Provider_registry_source.step setup ops );
          ( "target",
            timed Generated.Provider_registry_target.init Generated.Provider_registry_target.step setup ops );
          ("baseline", timed Baseline.Provider_registry.init Baseline.Provider_registry.step setup ops);
        ] );
  ]

(* A run repeated until it has taken min_time in all, as an average, with the number of runs *)
let measure min_time (r : run) =
  let rec go k s o =
    let s', o', a = r () in
    let s = s +. s' and o = o +. o' in
    if s +. o >= min_time then (k, s /. float k, o /. float k, a) else go (k + 1) s o
  in
  go 1 0. 0.

let () =
  let example = ref "provider_registry" and mix = ref "read" and seed = ref 1 and m = ref 10000 in
  let n0 = ref 1000 and n_max = ref 1_000_000 and reps = ref 3 and limit = ref 60. and min_time = ref 0.1 in
  Arg.parse
    [
      ("-example", Arg.Set_string example, " example name");
      ("-mix", Arg.Set_string mix, " read or write");
      ("-seed", Arg.Set_int seed, " seed of the first repetition");
      ("-m", Arg.Set_int m, " operations after the setup");
      ("-n0", Arg.Set_int n0, " first table size");
      ("-nmax", Arg.Set_int n_max, " largest table size");
      ("-reps", Arg.Set_int reps, " repetitions, each on its own workload");
      ("-limit", Arg.Set_float limit, " seconds of a run after which a program stops growing");
      ("-mintime", Arg.Set_float min_time, " seconds a measurement repeats a run for");
    ]
    (fun _ -> ())
    "bench [options]: CSV on stdout, progress on stderr";
  let programs = List.assoc !example examples in
  print_endline "example,mix,program,n,m,rep,runs,setup_s,ops_s,answers";
  (* The programs still growing *)
  let active = ref (List.map fst (programs !mix 0 0 0)) and n = ref !n0 in
  while !active <> [] && !n <= !n_max do
    let over = ref [] in
    for rep = 0 to !reps - 1 do
      List.iter
        (fun (p, r) ->
          if List.mem p !active then begin
            let k, s, o, a = measure !min_time r in
            Printf.printf "%s,%s,%s,%d,%d,%d,%d,%.6g,%.6g,%d\n%!" !example !mix p !n !m rep k s o a;
            Printf.eprintf "%s n=%d rep=%d: setup %.3gs, ops %.3gs\n%!" p !n rep s o;
            if s +. o > !limit then over := p :: !over
          end)
        (programs !mix (!seed + rep) !n !m)
    done;
    active := List.filter (fun p -> not (List.mem p !over)) !active;
    n := 2 * !n
  done
