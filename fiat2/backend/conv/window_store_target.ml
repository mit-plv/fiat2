open Generated.Window_store_target

let query_of_value = function
  | Extracted.VRecord [ (_, a0); (_, a1); (_, a2); (_, a3); (_, a4); (_, a5); (_, a6) ] ->
      ( (function Extracted.VInt n -> n | _ -> assert false) a0,
        (function Extracted.VString s -> s | _ -> assert false) a1,
        (function Extracted.VInt n -> n | _ -> assert false) a2,
        (function Extracted.VString s -> s | _ -> assert false) a3,
        (function Extracted.VInt n -> n | _ -> assert false) a4,
        (function Extracted.VInt n -> n | _ -> assert false) a5,
        (function Extracted.VString s -> s | _ -> assert false) a6 )
  | _ -> assert false

let value_of_query =
 fun (a0, a1, a2, a3, a4, a5, a6) ->
  Extracted.VRecord
    [
      ("from", (fun n -> Extracted.VInt n) a0);
      ("key", (fun s -> Extracted.VString s) a1);
      ("min_live", (fun n -> Extracted.VInt n) a2);
      ("op", (fun s -> Extracted.VString s) a3);
      ("start", (fun n -> Extracted.VInt n) a4);
      ("until", (fun n -> Extracted.VInt n) a5);
      ("value", (fun s -> Extracted.VString s) a6);
    ]

let value_of_answer =
 fun l ->
  Extracted.VList
    (List.map
       (fun (a0, a1, a2) ->
         Extracted.VRecord
           [
             ("key", (fun s -> Extracted.VString s) a0);
             ("start", (fun n -> Extracted.VInt n) a1);
             ("value", (fun s -> Extracted.VString s) a2);
           ])
       l)

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
