(* Checks the generated programs: on each example's pinned queries, against the answers its Rocq file pins;
   and on random workloads, against the extracted interpreter running the source and the target *)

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
  ]

let seeds = List.init 20 (fun i -> i + 1)

let () =
  List.iter
    (fun (ex : Extracted.example) ->
      let _, source, target = List.find (fun (n, _, _) -> n = ex.name) Conv.Programs.all in
      report (ex.name ^ " pinned source") (source ex.queries = ex.expected);
      report (ex.name ^ " pinned target") (target ex.queries = ex.expected);
      match List.assoc_opt ex.name workloads with
      | None -> ()
      | Some gen ->
          let agree =
            List.for_all
              (fun seed ->
                let qs = gen seed in
                let reference = Extracted.outputs ex.source qs in
                Extracted.outputs ex.target qs = reference && source qs = reference && target qs = reference)
              seeds
          in
          report (Printf.sprintf "%s random (%d workloads)" ex.name (List.length seeds)) agree)
    Extracted.examples;
  exit (if !ok then 0 else 1)
