(* Writes each example's source and target into the directory given: as programs, or as the modules converting
   their queries and answers from and to the extracted values, with programs.ml listing those *)

let write dir file text =
  let oc = open_out (Filename.concat dir file) in
  output_string oc text;
  close_out oc

let () =
  let kind = Sys.argv.(1) and dir = Sys.argv.(2) in
  let entry (ex : Extracted.example) =
    let gen side k =
      let m = Printf.sprintf "%s_%s" ex.name side in
      let prog, conv = Codegen.program ex.gstore ex.genv k in
      write dir (m ^ ".ml")
        (if kind = "programs" then prog else Printf.sprintf "open Generated.%s\n\n%s" (String.capitalize_ascii m) conv);
      String.capitalize_ascii m
    in
    let s = gen "source" ex.source and t = gen "target" ex.target in
    Printf.sprintf "  (%S, %s.run, %s.run)" ex.name s t
  in
  let entries = List.map entry Extracted.examples in
  if kind = "conv" then write dir "programs.ml" (Printf.sprintf "let all = [\n%s ]\n" (String.concat ";\n" entries))
