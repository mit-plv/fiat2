(* Runs each example's generated source and target on its queries and compares their answers with the
   ones its Rocq file pins *)

let () =
  let ok = ref true in
  List.iter
    (fun (ex : Extracted.example) ->
      let _, source, target = List.find (fun (n, _, _) -> n = ex.name) Generated.Programs.all in
      List.iter
        (fun (side, run) ->
          let good = run ex.queries = ex.expected in
          if not good then ok := false;
          Printf.printf "%s %s: %s\n" ex.name side (if good then "ok" else "MISMATCH"))
        [ ("source", source); ("target", target) ])
    Extracted.examples;
  exit (if !ok then 0 else 1)
