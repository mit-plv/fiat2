module K0 = struct
  type t = string

  let compare = String.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = string option

  let compare = Rt.cmp_option String.compare
end

module M1 = Map.Make (K1)
module S1 = Set.Make (K1)

module K2 = struct
  type t = string option * string * string

  let compare =
   fun (a0, a1, a2) (b0, b1, b2) ->
    match (Rt.cmp_option String.compare) a0 b0 with
    | 0 -> ( match String.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
    | c -> c
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

type query = string option * string * string * string
type answer = string option * S0.t * (string option * string * string) option

let init () =
  let s_areas =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with _, f, _ -> f) v__tup v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with _, _, f -> f) v__tup v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.add
              (match v__tup with f, _, _ -> f)
              (M2.update v__tup Rt.incr
                 (match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                 | None -> M2.empty
                 | Some v__b -> v__b))
              v__acc)
          M1.empty (List.rev []) )
  in
  s_areas

let step s_areas (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "create" then
    begin if
      (let v__pk_row =
         ( (match v_q with f, _, _, _ -> f),
           (match v_q with _, f, _, _ -> f),
           match v_q with _, _, f, _ -> f )
       in
       (M2.compare Int.compare)
         (match M0.find_opt (match v__pk_row with _, f, _ -> f) (match !s_areas with f, _, _ -> f) with
         | None -> M2.empty
         | Some v__r -> M2.update v__r Rt.incr M2.empty)
         M2.empty
       = 0)
      &&
      let v__pk_row =
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, f, _, _ -> f),
          match v_q with _, _, f, _ -> f )
      in
      (M2.compare Int.compare)
        (match M0.find_opt (match v__pk_row with _, _, f -> f) (match !s_areas with _, f, _ -> f) with
        | None -> M2.empty
        | Some v__r -> M2.update v__r Rt.incr M2.empty)
        M2.empty
      = 0
    then begin
      s_areas :=
        ( (let v__acc = match !s_areas with f, _, _ -> f in
           let v__tup =
             ( (match v_q with f, _, _, _ -> f),
               (match v_q with _, f, _, _ -> f),
               match v_q with _, _, f, _ -> f )
           in
           M0.add (match v__tup with _, f, _ -> f) v__tup v__acc),
          (let v__acc = match !s_areas with _, f, _ -> f in
           let v__tup =
             ( (match v_q with f, _, _, _ -> f),
               (match v_q with _, f, _, _ -> f),
               match v_q with _, _, f, _ -> f )
           in
           M0.add (match v__tup with _, _, f -> f) v__tup v__acc),
          let v__acc = match !s_areas with _, _, f -> f in
          let v__tup =
            ( (match v_q with f, _, _, _ -> f),
              (match v_q with _, f, _, _ -> f),
              match v_q with _, _, f, _ -> f )
          in
          M1.add
            (match v__tup with f, _, _ -> f)
            (M2.update v__tup Rt.incr
               (match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
               | None -> M2.empty
               | Some v__b -> v__b))
            v__acc )
    end
    else
      begin if
        match M0.find_opt (match v_q with _, _, f, _ -> f) (match !s_areas with _, f, _ -> f) with
        | None -> false
        | Some v__ -> true
      then begin
        emit
          ( Some
              ("The name "
              ^ (match v_q with _, _, f, _ -> f)
              ^ " ("
              ^ (match
                   M0.find_opt (match v_q with _, _, f, _ -> f) (match !s_areas with _, f, _ -> f)
                 with
                | None -> ""
                | Some v_a -> ( match v_a with _, _, f -> f))
              ^ ") is already in use"),
            S0.empty,
            None )
      end
      else begin
        ()
      end
      end
    end
  else
    begin if (match v_q with _, _, _, f -> f) = "delete" then begin
      s_areas :=
        ( M0.remove (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f),
          (match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) with
          | None -> ( match !s_areas with _, f, _ -> f)
          | Some v__r -> M0.remove (match v__r with _, _, f -> f) (match !s_areas with _, f, _ -> f)),
          match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) with
          | None -> ( match !s_areas with _, _, f -> f)
          | Some v__tup -> (
              let v__acc = match !s_areas with _, _, f -> f in
              match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
              | None -> v__acc
              | Some v__b ->
                  let v__b =
                    M2.fold (fun v k b -> M2.update v (Rt.decr k) b) (M2.update v__tup Rt.incr M2.empty) v__b
                  in
                  if (M2.compare Int.compare) v__b M2.empty = 0 then
                    M1.remove (match v__tup with f, _, _ -> f) v__acc
                  else M1.add (match v__tup with f, _, _ -> f) v__b v__acc) )
    end
    else
      begin if (match v_q with _, _, _, f -> f) = "update" then
        begin if
          (M2.compare Int.compare)
            (M2.fold
               (fun v_a n acc ->
                 M2.union
                   (fun _ a b -> Some (a + b))
                   acc
                   (M2.map
                      (fun k -> k * n)
                      (M2.fold
                         (fun v__pk_scan n acc ->
                           M2.union
                             (fun _ a b -> Some (a + b))
                             acc
                             (M2.map
                                (fun k -> k * n)
                                (if
                                   not
                                     ((match v__pk_scan with _, f, _ -> f)
                                     = match v_q with _, f, _, _ -> f)
                                 then M2.update v__pk_scan Rt.incr M2.empty
                                 else M2.empty)))
                         (match
                            M0.find_opt
                              (match
                                 ( (match v_q with f, _, _, _ -> f),
                                   (match v_a with _, f, _ -> f),
                                   match v_q with _, _, f, _ -> f )
                               with
                              | _, _, f -> f)
                              (match !s_areas with _, f, _ -> f)
                          with
                         | None -> M2.empty
                         | Some v__r -> M2.update v__r Rt.incr M2.empty)
                         M2.empty)))
               (match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) with
               | None -> M2.empty
               | Some v__r -> M2.update v__r Rt.incr M2.empty)
               M2.empty)
            M2.empty
          = 0
        then begin
          s_areas :=
            ( (match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) with
              | None -> ( match !s_areas with f, _, _ -> f)
              | Some v__r ->
                  let v__acc = match !s_areas with f, _, _ -> f in
                  let v__tup =
                    let v_a = v__r in
                    ( (match v_q with f, _, _, _ -> f),
                      (match v_a with _, f, _ -> f),
                      match v_q with _, _, f, _ -> f )
                  in
                  M0.add (match v__tup with _, f, _ -> f) v__tup v__acc),
              (match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) with
              | None -> ( match !s_areas with _, f, _ -> f)
              | Some v__r ->
                  let v__acc =
                    M0.remove (match v__r with _, _, f -> f) (match !s_areas with _, f, _ -> f)
                  in
                  let v__tup =
                    let v_a = v__r in
                    ( (match v_q with f, _, _, _ -> f),
                      (match v_a with _, f, _ -> f),
                      match v_q with _, _, f, _ -> f )
                  in
                  M0.add (match v__tup with _, _, f -> f) v__tup v__acc),
              match M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) with
              | None -> ( match !s_areas with _, _, f -> f)
              | Some v__tup ->
                  let v__acc = match !s_areas with _, _, f -> f in
                  let v__acc =
                    match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                    | None -> v__acc
                    | Some v__b ->
                        let v__b =
                          M2.fold
                            (fun v k b -> M2.update v (Rt.decr k) b)
                            (M2.update v__tup Rt.incr M2.empty) v__b
                        in
                        if (M2.compare Int.compare) v__b M2.empty = 0 then
                          M1.remove (match v__tup with f, _, _ -> f) v__acc
                        else M1.add (match v__tup with f, _, _ -> f) v__b v__acc
                  in
                  let v__tup =
                    let v_a = v__tup in
                    ( (match v_q with f, _, _, _ -> f),
                      (match v_a with _, f, _ -> f),
                      match v_q with _, _, f, _ -> f )
                  in
                  M1.add
                    (match v__tup with f, _, _ -> f)
                    (M2.update v__tup Rt.incr
                       (match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                       | None -> M2.empty
                       | Some v__b -> v__b))
                    v__acc )
        end
        else begin
          emit
            ( Some
                ("The name "
                ^ (match v_q with _, _, f, _ -> f)
                ^ " ("
                ^ (match
                     M0.find_opt (match v_q with _, _, f, _ -> f) (match !s_areas with _, f, _ -> f)
                   with
                  | None -> ""
                  | Some v_a -> ( match v_a with _, _, f -> f))
                ^ ") is already in use"),
              S0.empty,
              None )
        end
        end
      else
        begin if (match v_q with _, _, _, f -> f) = "floor_removed" then begin
          s_areas :=
            ( List.fold_left
                (fun v__acc v__tup ->
                  let v__tup =
                    let v_a = v__tup in
                    (None, (match v_a with _, f, _ -> f), match v_a with _, _, f -> f)
                  in
                  M0.add (match v__tup with _, f, _ -> f) v__tup v__acc)
                (match !s_areas with f, _, _ -> f)
                (List.rev
                   (List.concat_map
                      (fun (v, n) -> List.init n (fun _ -> v))
                      (M2.bindings
                         (match
                            M1.find_opt
                              (match v_q with f, _, _, _ -> f)
                              (match !s_areas with _, _, f -> f)
                          with
                         | None -> M2.empty
                         | Some v__b -> v__b)))),
              List.fold_left
                (fun v__acc v__tup ->
                  let v__tup =
                    let v_a = v__tup in
                    (None, (match v_a with _, f, _ -> f), match v_a with _, _, f -> f)
                  in
                  M0.add (match v__tup with _, _, f -> f) v__tup v__acc)
                (match !s_areas with _, f, _ -> f)
                (List.rev
                   (List.concat_map
                      (fun (v, n) -> List.init n (fun _ -> v))
                      (M2.bindings
                         (match
                            M1.find_opt
                              (match v_q with f, _, _, _ -> f)
                              (match !s_areas with _, _, f -> f)
                          with
                         | None -> M2.empty
                         | Some v__b -> v__b)))),
              List.fold_left
                (fun v__acc v__tup ->
                  let v__acc =
                    match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                    | None -> v__acc
                    | Some v__b ->
                        let v__b =
                          M2.fold
                            (fun v k b -> M2.update v (Rt.decr k) b)
                            (M2.update v__tup Rt.incr M2.empty) v__b
                        in
                        if (M2.compare Int.compare) v__b M2.empty = 0 then
                          M1.remove (match v__tup with f, _, _ -> f) v__acc
                        else M1.add (match v__tup with f, _, _ -> f) v__b v__acc
                  in
                  let v__tup =
                    let v_a = v__tup in
                    (None, (match v_a with _, f, _ -> f), match v_a with _, _, f -> f)
                  in
                  M1.add
                    (match v__tup with f, _, _ -> f)
                    (M2.update v__tup Rt.incr
                       (match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                       | None -> M2.empty
                       | Some v__b -> v__b))
                    v__acc)
                (match !s_areas with _, _, f -> f)
                (List.rev
                   (List.concat_map
                      (fun (v, n) -> List.init n (fun _ -> v))
                      (M2.bindings
                         (match
                            M1.find_opt
                              (match v_q with f, _, _, _ -> f)
                              (match !s_areas with _, _, f -> f)
                          with
                         | None -> M2.empty
                         | Some v__b -> v__b)))) )
        end
        else
          begin if (match v_q with _, _, _, f -> f) = "by_id" then begin
            emit
              ( None,
                S0.empty,
                M0.find_opt (match v_q with _, f, _, _ -> f) (match !s_areas with f, _, _ -> f) )
          end
          else
            begin if (match v_q with _, _, _, f -> f) = "by_name" then begin
              emit
                ( None,
                  S0.empty,
                  M0.find_opt (match v_q with _, _, f, _ -> f) (match !s_areas with _, f, _ -> f) )
            end
            else
              begin if (match v_q with _, _, _, f -> f) = "by_floor" then begin
                emit
                  ( None,
                    S2.fold
                      (fun v_a acc -> S0.union acc (S0.add (match v_a with _, f, _ -> f) S0.empty))
                      (M2.fold
                         (fun v _ s -> S2.add v s)
                         (match
                            M1.find_opt
                              (match v_q with f, _, _, _ -> f)
                              (match !s_areas with _, _, f -> f)
                          with
                         | None -> M2.empty
                         | Some v__b -> v__b)
                         S2.empty)
                      S0.empty,
                    None )
              end
              else begin
                ()
              end
              end
            end
          end
        end
      end
    end
