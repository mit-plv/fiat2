module K0 = struct
  type t = string

  let compare = String.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = string * string * string

  let compare =
   fun (a0, a1, a2) (b0, b1, b2) ->
    match String.compare a0 b0 with
    | 0 -> ( match String.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
    | c -> c
end

module M1 = Map.Make (K1)
module S1 = Set.Make (K1)

let init () =
  let s_providers =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with _, f, _ -> f) v__tup v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with f, _, _ -> f) v__tup v__acc)
          M0.empty (List.rev []) )
  in
  s_providers

let step s_providers v_q emit =
  if (match v_q with _, _, _, f -> f) = "add" then
    begin if
      (let v__pk_row =
         ( (match v_q with f, _, _, _ -> f),
           (match v_q with _, f, _, _ -> f),
           match v_q with _, _, f, _ -> f )
       in
       (M1.compare Int.compare)
         (match M0.find_opt (match v__pk_row with _, f, _ -> f) (match !s_providers with f, _ -> f) with
         | None -> M1.empty
         | Some v__r -> M1.update v__r Rt.incr M1.empty)
         M1.empty
       = 0)
      &&
      let v__pk_row =
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, f, _, _ -> f),
          match v_q with _, _, f, _ -> f )
      in
      (M1.compare Int.compare)
        (match M0.find_opt (match v__pk_row with f, _, _ -> f) (match !s_providers with _, f -> f) with
        | None -> M1.empty
        | Some v__r -> M1.update v__r Rt.incr M1.empty)
        M1.empty
      = 0
    then begin
      s_providers :=
        ( (let v__acc = match !s_providers with f, _ -> f in
           let v__tup =
             ( (match v_q with f, _, _, _ -> f),
               (match v_q with _, f, _, _ -> f),
               match v_q with _, _, f, _ -> f )
           in
           M0.add (match v__tup with _, f, _ -> f) v__tup v__acc),
          let v__acc = match !s_providers with _, f -> f in
          let v__tup =
            ( (match v_q with f, _, _, _ -> f),
              (match v_q with _, f, _, _ -> f),
              match v_q with _, _, f, _ -> f )
          in
          M0.add (match v__tup with f, _, _ -> f) v__tup v__acc )
    end
    else
      begin if
        match M0.find_opt (match v_q with f, _, _, _ -> f) (match !s_providers with _, f -> f) with
        | None -> false
        | Some v__ -> true
      then begin
        emit (Some "A Required Action Provider with given alias already exists.", None)
      end
      else begin
        ()
      end
      end
    end
  else
    begin if (match v_q with _, _, _, f -> f) = "rename" then
      begin if
        (M1.compare Int.compare)
          (M1.fold
             (fun v_p n acc ->
               M1.union
                 (fun _ a b -> Some (a + b))
                 acc
                 (M1.map
                    (fun k -> k * n)
                    (M1.fold
                       (fun v__pk_scan n acc ->
                         M1.union
                           (fun _ a b -> Some (a + b))
                           acc
                           (M1.map
                              (fun k -> k * n)
                              (if
                                 not
                                   ((match v__pk_scan with _, f, _ -> f) = match v_q with _, f, _, _ -> f)
                               then M1.update v__pk_scan Rt.incr M1.empty
                               else M1.empty)))
                       (match
                          M0.find_opt
                            (match
                               ( (match v_q with f, _, _, _ -> f),
                                 (match v_p with _, f, _ -> f),
                                 match v_p with _, _, f -> f )
                             with
                            | f, _, _ -> f)
                            (match !s_providers with _, f -> f)
                        with
                       | None -> M1.empty
                       | Some v__r -> M1.update v__r Rt.incr M1.empty)
                       M1.empty)))
             (match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_providers with f, _ -> f) with
             | None -> M1.empty
             | Some v__r -> M1.update v__r Rt.incr M1.empty)
             M1.empty)
          M1.empty
        = 0
      then begin
        s_providers :=
          ( (match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_providers with f, _ -> f) with
            | None -> ( match !s_providers with f, _ -> f)
            | Some v__r ->
                let v__acc = match !s_providers with f, _ -> f in
                let v__tup =
                  let v_p = v__r in
                  ( (match v_q with f, _, _, _ -> f),
                    (match v_p with _, f, _ -> f),
                    match v_p with _, _, f -> f )
                in
                M0.add (match v__tup with _, f, _ -> f) v__tup v__acc),
            match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_providers with f, _ -> f) with
            | None -> ( match !s_providers with _, f -> f)
            | Some v__r ->
                let v__acc =
                  M0.remove (match v__r with f, _, _ -> f) (match !s_providers with _, f -> f)
                in
                let v__tup =
                  let v_p = v__r in
                  ( (match v_q with f, _, _, _ -> f),
                    (match v_p with _, f, _ -> f),
                    match v_p with _, _, f -> f )
                in
                M0.add (match v__tup with f, _, _ -> f) v__tup v__acc )
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, _, _, f -> f) = "remove" then begin
        s_providers :=
          ( M0.remove (match v_q with _, f, _, _ -> f) (match !s_providers with f, _ -> f),
            match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_providers with f, _ -> f) with
            | None -> ( match !s_providers with _, f -> f)
            | Some v__r -> M0.remove (match v__r with f, _, _ -> f) (match !s_providers with _, f -> f) )
      end
      else
        begin if (match v_q with _, _, _, f -> f) = "by_id" then begin
          emit (None, M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_providers with f, _ -> f))
        end
        else
          begin if (match v_q with _, _, _, f -> f) = "by_alias" then begin
            emit (None, M0.find_opt (match v_q with f, _, _, _ -> f) (match !s_providers with _, f -> f))
          end
          else begin
            ()
          end
          end
        end
      end
    end

let query_of_value = function
  | Extracted.VRecord [ (_, a0); (_, a1); (_, a2); (_, a3) ] ->
      ( (function Extracted.VString s -> s | _ -> assert false) a0,
        (function Extracted.VString s -> s | _ -> assert false) a1,
        (function Extracted.VString s -> s | _ -> assert false) a2,
        (function Extracted.VString s -> s | _ -> assert false) a3 )
  | _ -> assert false

let value_of_answer =
 fun (a0, a1) ->
  Extracted.VRecord
    [
      ("error", (fun o -> Extracted.VOption (Option.map (fun s -> Extracted.VString s) o)) a0);
      ( "row",
        (fun o ->
          Extracted.VOption
            (Option.map
               (fun (a0, a1, a2) ->
                 Extracted.VRecord
                   [
                     ("alias", (fun s -> Extracted.VString s) a0);
                     ("id", (fun s -> Extracted.VString s) a1);
                     ("name", (fun s -> Extracted.VString s) a2);
                   ])
               o))
          a1 );
    ]

let run qs =
  let st = init () and out = ref [] in
  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;
  List.rev !out
