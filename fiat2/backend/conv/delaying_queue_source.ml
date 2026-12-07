open Generated.Delaying_queue_source

let query_of_value = function
  | Extracted.VRecord [ (_, a0); (_, a1); (_, a2); (_, a3) ] ->
      ( (function Extracted.VString s -> s | _ -> assert false) a0,
        (function Extracted.VInt n -> n | _ -> assert false) a1,
        (function Extracted.VInt n -> n | _ -> assert false) a2,
        (function Extracted.VString s -> s | _ -> assert false) a3 )
  | _ -> assert false

let value_of_query =
 fun (a0, a1, a2, a3) ->
  Extracted.VRecord
    [
      ("data", (fun s -> Extracted.VString s) a0);
      ("delay", (fun n -> Extracted.VInt n) a1);
      ("now", (fun n -> Extracted.VInt n) a2);
      ("op", (fun s -> Extracted.VString s) a3);
    ]

let value_of_answer =
 fun (a0, a1) ->
  Extracted.VRecord
    [
      ("next", (fun o -> Extracted.VOption (Option.map (fun n -> Extracted.VInt n) o)) a0);
      ( "ready",
        (fun l ->
          Extracted.VList
            (List.map
               (fun (a0, a1) ->
                 Extracted.VRecord
                   [
                     ("data", (fun s -> Extracted.VString s) a0); ("ready_at", (fun n -> Extracted.VInt n) a1);
                   ])
               l))
          a1 );
    ]

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
