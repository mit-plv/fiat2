open Generated.In_flight_requests_target

let query_of_value = function
  | Extracted.VRecord [ (_, a0); (_, a1); (_, a2); (_, a3); (_, a4) ] ->
      ( (function Extracted.VInt n -> n | _ -> assert false) a0,
        (function Extracted.VString s -> s | _ -> assert false) a1,
        (function Extracted.VInt n -> n | _ -> assert false) a2,
        (function Extracted.VString s -> s | _ -> assert false) a3,
        (function Extracted.VInt n -> n | _ -> assert false) a4 )
  | _ -> assert false

let value_of_query =
 fun (a0, a1, a2, a3, a4) ->
  Extracted.VRecord
    [
      ("id", (fun n -> Extracted.VInt n) a0);
      ("node", (fun s -> Extracted.VString s) a1);
      ("now", (fun n -> Extracted.VInt n) a2);
      ("op", (fun s -> Extracted.VString s) a3);
      ("timeout", (fun n -> Extracted.VInt n) a4);
    ]

let value_of_answer =
 fun (a0, a1, a2, a3, a4, a5, a6) ->
  Extracted.VRecord
    [
      ( "cleared",
        (fun l ->
          Extracted.VList
            (List.map
               (fun (a0, a1, a2) ->
                 Extracted.VRecord
                   [
                     ("deadline", (fun n -> Extracted.VInt n) a0);
                     ("id", (fun n -> Extracted.VInt n) a1);
                     ("node", (fun s -> Extracted.VString s) a2);
                   ])
               l))
          a0 );
      ( "completed",
        (fun o ->
          Extracted.VOption
            (Option.map
               (fun (a0, a1, a2) ->
                 Extracted.VRecord
                   [
                     ("deadline", (fun n -> Extracted.VInt n) a0);
                     ("id", (fun n -> Extracted.VInt n) a1);
                     ("node", (fun s -> Extracted.VString s) a2);
                   ])
               o))
          a1 );
      ("count", (fun n -> Extracted.VInt n) a2);
      ("error", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a3);
      ( "last",
        (fun o ->
          Extracted.VOption
            (Option.map
               (fun (a0, a1, a2) ->
                 Extracted.VRecord
                   [
                     ("deadline", (fun n -> Extracted.VInt n) a0);
                     ("id", (fun n -> Extracted.VInt n) a1);
                     ("node", (fun s -> Extracted.VString s) a2);
                   ])
               o))
          a4 );
      ("nodes", (fun s -> Extracted.VSet (List.map (fun s -> Extracted.VString s) (S0.elements s))) a5);
      ("sendable", (fun b -> Extracted.VBool b) a6);
    ]

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
