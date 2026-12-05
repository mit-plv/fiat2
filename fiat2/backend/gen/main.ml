(* Writes each example's source and target as OCaml modules into the directory given, with programs.ml
   listing them *)

let write dir file text =
  let oc = open_out (Filename.concat dir file) in
  output_string oc text;
  close_out oc

let () =
  let dir = Sys.argv.(1) in
  let entry (ex : Extracted.example) =
    let gen side k = write dir (Printf.sprintf "%s_%s.ml" ex.name side) (Codegen.program ex.gstore ex.genv k) in
    gen "source" ex.source;
    gen "target" ex.target;
    let m side = String.capitalize_ascii (Printf.sprintf "%s_%s" ex.name side) in
    Printf.sprintf "  (%S, %s.run, %s.run)" ex.name (m "source") (m "target")
  in
  let entries = List.map entry Extracted.examples in
  write dir "programs.ml" (Printf.sprintf "let all = [\n%s ]\n" (String.concat ";\n" entries))
