open Generated.Informer_cache_target

let query_of_value = function
  | Extracted.VRecord [ (_, a0); (_, a1); (_, a2); (_, a3) ] ->
      ( (function Extracted.VString s -> s | _ -> assert false) a0,
        (function Extracted.VString s -> s | _ -> assert false) a1,
        (function Extracted.VString s -> s | _ -> assert false) a2,
        (function Extracted.VString s -> s | _ -> assert false) a3 )
  | _ -> assert false

let value_of_query =
 fun (a0, a1, a2, a3) ->
  Extracted.VRecord
    [
      ("key", (fun s -> Extracted.VString s) a0);
      ("namespace", (fun s -> Extracted.VString s) a1);
      ("object", (fun s -> Extracted.VString s) a2);
      ("op", (fun s -> Extracted.VString s) a3);
    ]

let value_of_answer =
 fun (a0, a1, a2) ->
  Extracted.VRecord
    [
      ("count", (fun n -> Extracted.VInt n) a0);
      ( "listed",
        (fun b ->
          Extracted.VBag
            (List.map
               (fun (v, n) ->
                 ( (fun (a0, a1, a2) ->
                     Extracted.VRecord
                       [
                         ("key", (fun s -> Extracted.VString s) a0);
                         ("namespace", (fun s -> Extracted.VString s) a1);
                         ("object", (fun s -> Extracted.VString s) a2);
                       ])
                     v,
                   n ))
               (M0.bindings b)))
          a1 );
      ( "row",
        (fun o ->
          Extracted.VOption
            (Option.map
               (fun (a0, a1, a2) ->
                 Extracted.VRecord
                   [
                     ("key", (fun s -> Extracted.VString s) a0);
                     ("namespace", (fun s -> Extracted.VString s) a1);
                     ("object", (fun s -> Extracted.VString s) a2);
                   ])
               o))
          a2 );
    ]

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
