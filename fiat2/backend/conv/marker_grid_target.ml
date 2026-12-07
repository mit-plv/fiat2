open Generated.Marker_grid_target

let query_of_value = function
  | Extracted.VRecord [ (_, a0); (_, a1); (_, a2); (_, a3) ] ->
      ( (function Extracted.VInt n -> n | _ -> assert false) a0,
        (function Extracted.VString s -> s | _ -> assert false) a1,
        (function Extracted.VInt n -> n | _ -> assert false) a2,
        (function Extracted.VInt n -> n | _ -> assert false) a3 )
  | _ -> assert false

let value_of_query =
 fun (a0, a1, a2, a3) ->
  Extracted.VRecord
    [
      ("id", (fun n -> Extracted.VInt n) a0);
      ("op", (fun s -> Extracted.VString s) a1);
      ("x", (fun n -> Extracted.VInt n) a2);
      ("y", (fun n -> Extracted.VInt n) a3);
    ]

let value_of_answer =
 fun b ->
  Extracted.VBag
    (List.map
       (fun (v, n) ->
         ( (fun (a0, a1, a2) ->
             Extracted.VRecord
               [
                 ("id", (fun n -> Extracted.VInt n) a0);
                 ("x", (fun n -> Extracted.VInt n) a1);
                 ("y", (fun n -> Extracted.VInt n) a2);
               ])
             v,
           n ))
       (M0.bindings b))

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
