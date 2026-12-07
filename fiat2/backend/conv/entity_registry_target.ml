open Generated.Entity_registry_target

let query_of_value = function
  | Extracted.VRecord
      [ (_, a0); (_, a1); (_, a2); (_, a3); (_, a4); (_, a5); (_, a6); (_, a7); (_, a8); (_, a9); (_, a10) ]
    ->
      ( (function
          | Extracted.VOption o -> Option.map (function Extracted.VString s -> s | _ -> assert false) o
          | _ -> assert false)
          a0,
        (function
          | Extracted.VOption o -> Option.map (function Extracted.VString s -> s | _ -> assert false) o
          | _ -> assert false)
          a1,
        (function Extracted.VString s -> s | _ -> assert false) a2,
        (function
          | Extracted.VOption o -> Option.map (function Extracted.VString s -> s | _ -> assert false) o
          | _ -> assert false)
          a3,
        (function Extracted.VString s -> s | _ -> assert false) a4,
        (function Extracted.VString s -> s | _ -> assert false) a5,
        (function Extracted.VString s -> s | _ -> assert false) a6,
        (function Extracted.VString s -> s | _ -> assert false) a7,
        (function Extracted.VString s -> s | _ -> assert false) a8,
        (function Extracted.VString s -> s | _ -> assert false) a9,
        (function Extracted.VString s -> s | _ -> assert false) a10 )
  | _ -> assert false

let value_of_query =
 fun (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10) ->
  Extracted.VRecord
    [
      ("area_id", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a0);
      ("config_entry_id", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a1);
      ("device", (fun s -> Extracted.VString s) a2);
      ("device_id", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a3);
      ("domain", (fun s -> Extracted.VString s) a4);
      ("entity_id", (fun s -> Extracted.VString s) a5);
      ("entry_domain", (fun s -> Extracted.VString s) a6);
      ("entry_id", (fun s -> Extracted.VString s) a7);
      ("op", (fun s -> Extracted.VString s) a8);
      ("platform", (fun s -> Extracted.VString s) a9);
      ("unique_id", (fun s -> Extracted.VString s) a10);
    ]

let value_of_answer =
 fun (a0, a1, a2, a3) ->
  Extracted.VRecord
    [
      ("error", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a0);
      ("id", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a1);
      ("ids", (fun s -> Extracted.VSet (List.map (fun s -> Extracted.VString s) (S0.elements s))) a2);
      ( "row",
        (fun o ->
          Extracted.VOption
            (Option.map
               (fun (a0, a1, a2, a3, a4, a5, a6) ->
                 Extracted.VRecord
                   [
                     ("area_id", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a0);
                     ( "config_entry_id",
                       (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a1 );
                     ( "device_id",
                       (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a2 );
                     ("domain", (fun s -> Extracted.VString s) a3);
                     ("entity_id", (fun s -> Extracted.VString s) a4);
                     ("platform", (fun s -> Extracted.VString s) a5);
                     ("unique_id", (fun s -> Extracted.VString s) a6);
                   ])
               o))
          a3 );
    ]

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
