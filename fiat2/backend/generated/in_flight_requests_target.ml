module K0 = struct
  type t = string

  let compare = String.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = int

  let compare = Int.compare
end

module M1 = Map.Make (K1)
module S1 = Set.Make (K1)

module K2 = struct
  type t = unit

  let compare = fun () () -> 0
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

module K3 = struct
  type t = int * int * string

  let compare =
   fun (a0, a1, a2) (b0, b1, b2) ->
    match Int.compare a0 b0 with
    | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
    | c -> c
end

module M3 = Map.Make (K3)
module S3 = Set.Make (K3)

type query = int * string * int * string * int

type answer =
  (int * int * string) list
  * (int * int * string) option
  * int
  * string option
  * (int * int * string) option
  * S0.t
  * bool

let init () =
  let s_requests =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M1.add (match v__tup with _, f, _ -> f) v__tup v__acc)
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M0.add
              (match v__tup with _, _, f -> f)
              (v__tup
              ::
              (match M0.find_opt (match v__tup with _, _, f -> f) v__acc with
              | None -> []
              | Some v__b -> v__b))
              v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M0.add
              (match v__tup with _, _, f -> f)
              ((match M0.find_opt (match v__tup with _, _, f -> f) v__acc with
                 | None -> 0
                 | Some v__n -> v__n)
              + 1)
              v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M2.add () ((match M2.find_opt () v__acc with None -> 0 | Some v__n -> v__n) + 1) v__acc)
          M2.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.add
              (match v__tup with f, _, _ -> f)
              (M3.update v__tup Rt.incr
                 (match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                 | None -> M3.empty
                 | Some v__b -> v__b))
              v__acc)
          M1.empty (List.rev []) )
  in
  s_requests

let step s_requests (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f, _ -> f) = "add" then
    begin if
      let v__pk_row =
        ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
          (match v_q with f, _, _, _, _ -> f),
          match v_q with _, f, _, _, _ -> f )
      in
      (M3.compare Int.compare)
        (match
           M1.find_opt (match v__pk_row with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
         with
        | None -> M3.empty
        | Some v__r -> M3.update v__r Rt.incr M3.empty)
        M3.empty
      = 0
    then begin
      s_requests :=
        ( (let v__acc = match !s_requests with f, _, _, _, _ -> f in
           let v__tup =
             ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
               (match v_q with f, _, _, _, _ -> f),
               match v_q with _, f, _, _, _ -> f )
           in
           M1.add (match v__tup with _, f, _ -> f) v__tup v__acc),
          (let v__acc = match !s_requests with _, f, _, _, _ -> f in
           let v__tup =
             ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
               (match v_q with f, _, _, _, _ -> f),
               match v_q with _, f, _, _, _ -> f )
           in
           M0.add
             (match v__tup with _, _, f -> f)
             (v__tup
             ::
             (match M0.find_opt (match v__tup with _, _, f -> f) v__acc with
             | None -> []
             | Some v__b -> v__b))
             v__acc),
          (let v__acc = match !s_requests with _, _, f, _, _ -> f in
           let v__tup =
             ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
               (match v_q with f, _, _, _, _ -> f),
               match v_q with _, f, _, _, _ -> f )
           in
           M0.add
             (match v__tup with _, _, f -> f)
             ((match M0.find_opt (match v__tup with _, _, f -> f) v__acc with
                | None -> 0
                | Some v__n -> v__n)
             + 1)
             v__acc),
          (let v__acc = match !s_requests with _, _, _, f, _ -> f in
           M2.add () ((match M2.find_opt () v__acc with None -> 0 | Some v__n -> v__n) + 1) v__acc),
          let v__acc = match !s_requests with _, _, _, _, f -> f in
          let v__tup =
            ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
              (match v_q with f, _, _, _, _ -> f),
              match v_q with _, f, _, _, _ -> f )
          in
          M1.add
            (match v__tup with f, _, _ -> f)
            (M3.update v__tup Rt.incr
               (match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
               | None -> M3.empty
               | Some v__b -> v__b))
            v__acc )
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, _, f, _ -> f) = "complete_next" then
      begin if
        (match
           M0.find_opt (match v_q with _, f, _, _, _ -> f) (match !s_requests with _, _, f, _, _ -> f)
         with
          | None -> 0
          | Some v__n -> v__n)
        = 0
      then begin
        emit
          ( [],
            None,
            0,
            Some ("There are no in-flight requests for node " ^ match v_q with _, f, _, _, _ -> f),
            None,
            S0.empty,
            false )
      end
      else begin
        List.iter
          (fun v_o ->
            emit ([], Some v_o, 0, None, None, S0.empty, false);
            s_requests :=
              ( M1.remove (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f),
                (match
                   M1.find_opt (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
                 with
                | None -> ( match !s_requests with _, f, _, _, _ -> f)
                | Some v__tup -> (
                    let v__acc = match !s_requests with _, f, _, _, _ -> f in
                    match M0.find_opt (match v__tup with _, _, f -> f) v__acc with
                    | None -> v__acc
                    | Some v__b ->
                        let v__b =
                          List.concat_map
                            (fun v__y ->
                              if
                                not
                                  ((fun (a0, a1, a2) (b0, b1, b2) ->
                                     match Int.compare a0 b0 with
                                     | 0 -> (
                                         match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
                                     | c -> c)
                                     v__y v__tup
                                  = 0)
                              then v__y :: []
                              else [])
                            v__b
                        in
                        if
                          (Rt.cmp_list (fun (a0, a1, a2) (b0, b1, b2) ->
                               match Int.compare a0 b0 with
                               | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
                               | c -> c))
                            [] v__b
                          = 0
                        then M0.remove (match v__tup with _, _, f -> f) v__acc
                        else M0.add (match v__tup with _, _, f -> f) v__b v__acc)),
                (match
                   M1.find_opt (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
                 with
                | None -> ( match !s_requests with _, _, f, _, _ -> f)
                | Some v__r -> (
                    let v__acc = match !s_requests with _, _, f, _, _ -> f in
                    match M0.find_opt (match v__r with _, _, f -> f) v__acc with
                    | None -> v__acc
                    | Some v__n ->
                        if v__n = 1 then M0.remove (match v__r with _, _, f -> f) v__acc
                        else M0.add (match v__r with _, _, f -> f) (v__n - 1) v__acc)),
                (let v__acc = match !s_requests with _, _, _, f, _ -> f in
                 match M2.find_opt () v__acc with
                 | None -> v__acc
                 | Some v__n ->
                     if
                       v__n
                       = M3.fold
                           (fun _ n s -> s + n)
                           (match
                              M1.find_opt
                                (match v_o with _, f, _ -> f)
                                (match !s_requests with f, _, _, _, _ -> f)
                            with
                           | None -> M3.empty
                           | Some v__r -> M3.update v__r Rt.incr M3.empty)
                           0
                     then M2.remove () v__acc
                     else
                       M2.add ()
                         (v__n
                         - M3.fold
                             (fun _ n s -> s + n)
                             (match
                                M1.find_opt
                                  (match v_o with _, f, _ -> f)
                                  (match !s_requests with f, _, _, _, _ -> f)
                              with
                             | None -> M3.empty
                             | Some v__r -> M3.update v__r Rt.incr M3.empty)
                             0)
                         v__acc),
                match
                  M1.find_opt (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
                with
                | None -> ( match !s_requests with _, _, _, _, f -> f)
                | Some v__tup -> (
                    let v__acc = match !s_requests with _, _, _, _, f -> f in
                    match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                    | None -> v__acc
                    | Some v__b ->
                        let v__b =
                          M3.fold
                            (fun v k b -> M3.update v (Rt.decr k) b)
                            (M3.update v__tup Rt.incr M3.empty) v__b
                        in
                        if (M3.compare Int.compare) v__b M3.empty = 0 then
                          M1.remove (match v__tup with f, _, _ -> f) v__acc
                        else M1.add (match v__tup with f, _, _ -> f) v__b v__acc) ))
          (match
             List.fold_left
               (fun v_found v_r -> Some (match v_found with None -> v_r | Some v_f -> v_f))
               None
               (List.rev
                  (match
                     M0.find_opt
                       (match v_q with _, f, _, _, _ -> f)
                       (match !s_requests with _, f, _, _, _ -> f)
                   with
                  | None -> []
                  | Some v__b -> v__b))
           with
          | None -> []
          | Some v_o -> v_o :: [])
      end
      end
    else
      begin if (match v_q with _, _, _, f, _ -> f) = "complete_last_sent" then
        begin if
          (match
             M0.find_opt (match v_q with _, f, _, _, _ -> f) (match !s_requests with _, _, f, _, _ -> f)
           with
            | None -> 0
            | Some v__n -> v__n)
          = 0
        then begin
          emit
            ( [],
              None,
              0,
              Some ("There are no in-flight requests for node " ^ match v_q with _, f, _, _, _ -> f),
              None,
              S0.empty,
              false )
        end
        else begin
          List.iter
            (fun v_o ->
              emit ([], Some v_o, 0, None, None, S0.empty, false);
              s_requests :=
                ( M1.remove (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f),
                  (match
                     M1.find_opt (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
                   with
                  | None -> ( match !s_requests with _, f, _, _, _ -> f)
                  | Some v__tup -> (
                      let v__acc = match !s_requests with _, f, _, _, _ -> f in
                      match M0.find_opt (match v__tup with _, _, f -> f) v__acc with
                      | None -> v__acc
                      | Some v__b ->
                          let v__b =
                            List.concat_map
                              (fun v__y ->
                                if
                                  not
                                    ((fun (a0, a1, a2) (b0, b1, b2) ->
                                       match Int.compare a0 b0 with
                                       | 0 -> (
                                           match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
                                       | c -> c)
                                       v__y v__tup
                                    = 0)
                                then v__y :: []
                                else [])
                              v__b
                          in
                          if
                            (Rt.cmp_list (fun (a0, a1, a2) (b0, b1, b2) ->
                                 match Int.compare a0 b0 with
                                 | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
                                 | c -> c))
                              [] v__b
                            = 0
                          then M0.remove (match v__tup with _, _, f -> f) v__acc
                          else M0.add (match v__tup with _, _, f -> f) v__b v__acc)),
                  (match
                     M1.find_opt (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
                   with
                  | None -> ( match !s_requests with _, _, f, _, _ -> f)
                  | Some v__r -> (
                      let v__acc = match !s_requests with _, _, f, _, _ -> f in
                      match M0.find_opt (match v__r with _, _, f -> f) v__acc with
                      | None -> v__acc
                      | Some v__n ->
                          if v__n = 1 then M0.remove (match v__r with _, _, f -> f) v__acc
                          else M0.add (match v__r with _, _, f -> f) (v__n - 1) v__acc)),
                  (let v__acc = match !s_requests with _, _, _, f, _ -> f in
                   match M2.find_opt () v__acc with
                   | None -> v__acc
                   | Some v__n ->
                       if
                         v__n
                         = M3.fold
                             (fun _ n s -> s + n)
                             (match
                                M1.find_opt
                                  (match v_o with _, f, _ -> f)
                                  (match !s_requests with f, _, _, _, _ -> f)
                              with
                             | None -> M3.empty
                             | Some v__r -> M3.update v__r Rt.incr M3.empty)
                             0
                       then M2.remove () v__acc
                       else
                         M2.add ()
                           (v__n
                           - M3.fold
                               (fun _ n s -> s + n)
                               (match
                                  M1.find_opt
                                    (match v_o with _, f, _ -> f)
                                    (match !s_requests with f, _, _, _, _ -> f)
                                with
                               | None -> M3.empty
                               | Some v__r -> M3.update v__r Rt.incr M3.empty)
                               0)
                           v__acc),
                  match
                    M1.find_opt (match v_o with _, f, _ -> f) (match !s_requests with f, _, _, _, _ -> f)
                  with
                  | None -> ( match !s_requests with _, _, _, _, f -> f)
                  | Some v__tup -> (
                      let v__acc = match !s_requests with _, _, _, _, f -> f in
                      match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                      | None -> v__acc
                      | Some v__b ->
                          let v__b =
                            M3.fold
                              (fun v k b -> M3.update v (Rt.decr k) b)
                              (M3.update v__tup Rt.incr M3.empty) v__b
                          in
                          if (M3.compare Int.compare) v__b M3.empty = 0 then
                            M1.remove (match v__tup with f, _, _ -> f) v__acc
                          else M1.add (match v__tup with f, _, _ -> f) v__b v__acc) ))
            (match
               List.fold_left
                 (fun v_found v_r -> Some v_r)
                 None
                 (List.rev
                    (match
                       M0.find_opt
                         (match v_q with _, f, _, _, _ -> f)
                         (match !s_requests with _, f, _, _, _ -> f)
                     with
                    | None -> []
                    | Some v__b -> v__b))
             with
            | None -> []
            | Some v_o -> v_o :: [])
        end
        end
      else
        begin if (match v_q with _, _, _, f, _ -> f) = "last_sent" then
          begin if
            (match
               M0.find_opt (match v_q with _, f, _, _, _ -> f) (match !s_requests with _, _, f, _, _ -> f)
             with
              | None -> 0
              | Some v__n -> v__n)
            = 0
          then begin
            emit
              ( [],
                None,
                0,
                Some ("There are no in-flight requests for node " ^ match v_q with _, f, _, _, _ -> f),
                None,
                S0.empty,
                false )
          end
          else begin
            emit
              ( [],
                None,
                0,
                None,
                List.fold_left
                  (fun v_found v_r -> Some v_r)
                  None
                  (List.rev
                     (match
                        M0.find_opt
                          (match v_q with _, f, _, _, _ -> f)
                          (match !s_requests with _, f, _, _, _ -> f)
                      with
                     | None -> []
                     | Some v__b -> v__b)),
                S0.empty,
                false )
          end
          end
        else
          begin if (match v_q with _, _, _, f, _ -> f) = "clear_all" then begin
            emit
              ( List.fold_left
                  (fun v_acc v_r -> v_acc @ (v_r :: []))
                  []
                  (List.rev
                     (match
                        M0.find_opt
                          (match v_q with _, f, _, _, _ -> f)
                          (match !s_requests with _, f, _, _, _ -> f)
                      with
                     | None -> []
                     | Some v__b -> v__b)),
                None,
                0,
                None,
                None,
                S0.empty,
                false );
            s_requests :=
              ( List.fold_left
                  (fun v__acc v__tup -> M1.remove (match v__tup with _, f, _ -> f) v__acc)
                  (match !s_requests with f, _, _, _, _ -> f)
                  (List.rev
                     (match
                        M0.find_opt
                          (match v_q with _, f, _, _, _ -> f)
                          (match !s_requests with _, f, _, _, _ -> f)
                      with
                     | None -> []
                     | Some v__b -> v__b)),
                M0.remove (match v_q with _, f, _, _, _ -> f) (match !s_requests with _, f, _, _, _ -> f),
                M0.remove (match v_q with _, f, _, _, _ -> f) (match !s_requests with _, _, f, _, _ -> f),
                (let v__acc = match !s_requests with _, _, _, f, _ -> f in
                 match M2.find_opt () v__acc with
                 | None -> v__acc
                 | Some v__n ->
                     if
                       v__n
                       =
                       match
                         M0.find_opt
                           (match v_q with _, f, _, _, _ -> f)
                           (match !s_requests with _, _, f, _, _ -> f)
                       with
                       | None -> 0
                       | Some v__n -> v__n
                     then M2.remove () v__acc
                     else
                       M2.add ()
                         (v__n
                         -
                         match
                           M0.find_opt
                             (match v_q with _, f, _, _, _ -> f)
                             (match !s_requests with _, _, f, _, _ -> f)
                         with
                         | None -> 0
                         | Some v__n -> v__n)
                         v__acc),
                List.fold_left
                  (fun v__acc v__tup ->
                    match M1.find_opt (match v__tup with f, _, _ -> f) v__acc with
                    | None -> v__acc
                    | Some v__b ->
                        let v__b =
                          M3.fold
                            (fun v k b -> M3.update v (Rt.decr k) b)
                            (M3.update v__tup Rt.incr M3.empty) v__b
                        in
                        if (M3.compare Int.compare) v__b M3.empty = 0 then
                          M1.remove (match v__tup with f, _, _ -> f) v__acc
                        else M1.add (match v__tup with f, _, _ -> f) v__b v__acc)
                  (match !s_requests with _, _, _, _, f -> f)
                  (List.rev
                     (match
                        M0.find_opt
                          (match v_q with _, f, _, _, _ -> f)
                          (match !s_requests with _, f, _, _, _ -> f)
                      with
                     | None -> []
                     | Some v__b -> v__b)) )
          end
          else
            begin if (match v_q with _, _, _, f, _ -> f) = "count_node" then begin
              emit
                ( [],
                  None,
                  (match
                     M0.find_opt
                       (match v_q with _, f, _, _, _ -> f)
                       (match !s_requests with _, _, f, _, _ -> f)
                   with
                  | None -> 0
                  | Some v__n -> v__n),
                  None,
                  None,
                  S0.empty,
                  false )
            end
            else
              begin if (match v_q with _, _, _, f, _ -> f) = "count" then begin
                emit
                  ( [],
                    None,
                    (match M2.find_opt () (match !s_requests with _, _, _, f, _ -> f) with
                    | None -> 0
                    | Some v__n -> v__n),
                    None,
                    None,
                    S0.empty,
                    false )
              end
              else
                begin if (match v_q with _, _, _, f, _ -> f) = "can_send_more" then begin
                  emit
                    ( [],
                      None,
                      0,
                      None,
                      None,
                      S0.empty,
                      (match
                         M0.find_opt
                           (match v_q with _, f, _, _, _ -> f)
                           (match !s_requests with _, _, f, _, _ -> f)
                       with
                        | None -> 0
                        | Some v__n -> v__n)
                      < 5 )
                end
                else
                  begin if (match v_q with _, _, _, f, _ -> f) = "timed_out" then begin
                    emit
                      ( [],
                        None,
                        0,
                        None,
                        None,
                        S3.fold
                          (fun v_r acc -> S0.union acc (S0.add (match v_r with _, _, f -> f) S0.empty))
                          (M3.fold
                             (fun v _ s -> S3.add v s)
                             (M1.fold
                                (fun _ v__b acc -> M3.union (fun _ a b -> Some (a + b)) acc v__b)
                                (Rt.dict_range M1.split M1.add
                                   (match !s_requests with _, _, _, _, f -> f)
                                   None
                                   (Some (match v_q with _, _, f, _, _ -> f)))
                                M3.empty)
                             S3.empty)
                          S0.empty,
                        false )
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
      end
    end
