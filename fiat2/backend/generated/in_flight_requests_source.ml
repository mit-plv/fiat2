module K0 = struct
  type t = string

  let compare = String.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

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
  let s_requests = ref [] in
  s_requests

let step s_requests (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f, _ -> f) = "add" then
    begin if
      (let v__new =
         ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
           (match v_q with f, _, _, _, _ -> f),
           match v_q with _, f, _, _, _ -> f )
         :: !s_requests
       in
       List.fold_left
         (fun v__acc v__r ->
           if
             List.length
               (List.concat_map
                  (fun v__r2 ->
                    if (match v__r2 with _, f, _ -> f) = match v__r with _, f, _ -> f then v__r2 :: []
                    else [])
                  v__new)
             = 1
           then v__acc
           else false)
         true (List.rev v__new))
      && true
    then begin
      s_requests :=
        ( ((match v_q with _, _, f, _, _ -> f) + match v_q with _, _, _, _, f -> f),
          (match v_q with f, _, _, _, _ -> f),
          match v_q with _, f, _, _, _ -> f )
        :: !s_requests
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, _, f, _ -> f) = "complete_next" then
      begin if
        List.length
          (List.concat_map
             (fun v_r ->
               if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: [] else [])
             !s_requests)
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
            if
              (let v__new =
                 List.concat_map
                   (fun v_r ->
                     if not ((match v_r with _, f, _ -> f) = match v_o with _, f, _ -> f) then v_r :: []
                     else [])
                   !s_requests
               in
               List.fold_left
                 (fun v__acc v__r ->
                   if
                     List.length
                       (List.concat_map
                          (fun v__r2 ->
                            if (match v__r2 with _, f, _ -> f) = match v__r with _, f, _ -> f then v__r2 :: []
                            else [])
                          v__new)
                     = 1
                   then v__acc
                   else false)
                 true (List.rev v__new))
              && true
            then begin
              s_requests :=
                List.concat_map
                  (fun v_r ->
                    if not ((match v_r with _, f, _ -> f) = match v_o with _, f, _ -> f) then v_r :: []
                    else [])
                  !s_requests
            end
            else begin
              ()
            end)
          (match
             List.fold_left
               (fun v_found v_r -> Some (match v_found with None -> v_r | Some v_f -> v_f))
               None
               (List.rev
                  (List.concat_map
                     (fun v_r ->
                       if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                       else [])
                     !s_requests))
           with
          | None -> []
          | Some v_o -> v_o :: [])
      end
      end
    else
      begin if (match v_q with _, _, _, f, _ -> f) = "complete_last_sent" then
        begin if
          List.length
            (List.concat_map
               (fun v_r ->
                 if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                 else [])
               !s_requests)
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
              if
                (let v__new =
                   List.concat_map
                     (fun v_r ->
                       if not ((match v_r with _, f, _ -> f) = match v_o with _, f, _ -> f) then v_r :: []
                       else [])
                     !s_requests
                 in
                 List.fold_left
                   (fun v__acc v__r ->
                     if
                       List.length
                         (List.concat_map
                            (fun v__r2 ->
                              if (match v__r2 with _, f, _ -> f) = match v__r with _, f, _ -> f then
                                v__r2 :: []
                              else [])
                            v__new)
                       = 1
                     then v__acc
                     else false)
                   true (List.rev v__new))
                && true
              then begin
                s_requests :=
                  List.concat_map
                    (fun v_r ->
                      if not ((match v_r with _, f, _ -> f) = match v_o with _, f, _ -> f) then v_r :: []
                      else [])
                    !s_requests
              end
              else begin
                ()
              end)
            (match
               List.fold_left
                 (fun v_found v_r -> Some v_r)
                 None
                 (List.rev
                    (List.concat_map
                       (fun v_r ->
                         if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                         else [])
                       !s_requests))
             with
            | None -> []
            | Some v_o -> v_o :: [])
        end
        end
      else
        begin if (match v_q with _, _, _, f, _ -> f) = "last_sent" then
          begin if
            List.length
              (List.concat_map
                 (fun v_r ->
                   if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                   else [])
                 !s_requests)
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
                     (List.concat_map
                        (fun v_r ->
                          if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                          else [])
                        !s_requests)),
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
                     (List.concat_map
                        (fun v_r ->
                          if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                          else [])
                        !s_requests)),
                None,
                0,
                None,
                None,
                S0.empty,
                false );
            if
              (let v__new =
                 List.concat_map
                   (fun v_r ->
                     if not ((match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f) then v_r :: []
                     else [])
                   !s_requests
               in
               List.fold_left
                 (fun v__acc v__r ->
                   if
                     List.length
                       (List.concat_map
                          (fun v__r2 ->
                            if (match v__r2 with _, f, _ -> f) = match v__r with _, f, _ -> f then v__r2 :: []
                            else [])
                          v__new)
                     = 1
                   then v__acc
                   else false)
                 true (List.rev v__new))
              && true
            then begin
              s_requests :=
                List.concat_map
                  (fun v_r ->
                    if not ((match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f) then v_r :: []
                    else [])
                  !s_requests
            end
            else begin
              ()
            end
          end
          else
            begin if (match v_q with _, _, _, f, _ -> f) = "count_node" then begin
              emit
                ( [],
                  None,
                  List.length
                    (List.concat_map
                       (fun v_r ->
                         if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then v_r :: []
                         else [])
                       !s_requests),
                  None,
                  None,
                  S0.empty,
                  false )
            end
            else
              begin if (match v_q with _, _, _, f, _ -> f) = "count" then begin
                emit ([], None, List.length !s_requests, None, None, S0.empty, false)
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
                      List.length
                        (List.concat_map
                           (fun v_r ->
                             if (match v_r with _, _, f -> f) = match v_q with _, f, _, _, _ -> f then
                               v_r :: []
                             else [])
                           !s_requests)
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
                        S0.of_list
                          (List.concat_map
                             (fun v_r ->
                               if (match v_r with f, _, _ -> f) < match v_q with _, _, f, _, _ -> f then
                                 (match v_r with _, _, f -> f) :: []
                               else [])
                             !s_requests),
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
