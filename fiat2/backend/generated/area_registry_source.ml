module K0 = struct
  type t = string

  let compare = String.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

type query = string option * string * string * string
type answer = string option * S0.t * (string option * string * string) option

let init () =
  let s_areas = ref [] in
  s_areas

let step s_areas (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "create" then
    begin if
      (let v__new =
         ( (match v_q with f, _, _, _ -> f),
           (match v_q with _, f, _, _ -> f),
           match v_q with _, _, f, _ -> f )
         :: !s_areas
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
      && (let v__new =
            ( (match v_q with f, _, _, _ -> f),
              (match v_q with _, f, _, _ -> f),
              match v_q with _, _, f, _ -> f )
            :: !s_areas
          in
          List.fold_left
            (fun v__acc v__r ->
              if
                List.length
                  (List.concat_map
                     (fun v__r2 ->
                       if (match v__r2 with _, _, f -> f) = match v__r with _, _, f -> f then v__r2 :: []
                       else [])
                     v__new)
                = 1
              then v__acc
              else false)
            true (List.rev v__new))
      && true
    then begin
      s_areas :=
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, f, _, _ -> f),
          match v_q with _, _, f, _ -> f )
        :: !s_areas
    end
    else
      begin if
        match
          List.fold_left
            (fun v_found v_a -> Some v_a)
            None
            (List.rev
               (List.concat_map
                  (fun v_a ->
                    if (match v_a with _, _, f -> f) = match v_q with _, _, f, _ -> f then v_a :: []
                    else [])
                  !s_areas))
        with
        | None -> false
        | Some v__ -> true
      then begin
        emit
          ( Some
              ("The name "
              ^ (match v_q with _, _, f, _ -> f)
              ^ " ("
              ^ (match
                   List.fold_left
                     (fun v_found v_a -> Some v_a)
                     None
                     (List.rev
                        (List.concat_map
                           (fun v_a ->
                             if (match v_a with _, _, f -> f) = match v_q with _, _, f, _ -> f then v_a :: []
                             else [])
                           !s_areas))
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
    begin if (match v_q with _, _, _, f -> f) = "delete" then
      begin if
        (let v__new =
           List.concat_map
             (fun v_a ->
               if not ((match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f) then v_a :: []
               else [])
             !s_areas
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
        && (let v__new =
              List.concat_map
                (fun v_a ->
                  if not ((match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f) then v_a :: []
                  else [])
                !s_areas
            in
            List.fold_left
              (fun v__acc v__r ->
                if
                  List.length
                    (List.concat_map
                       (fun v__r2 ->
                         if (match v__r2 with _, _, f -> f) = match v__r with _, _, f -> f then v__r2 :: []
                         else [])
                       v__new)
                  = 1
                then v__acc
                else false)
              true (List.rev v__new))
        && true
      then begin
        s_areas :=
          List.concat_map
            (fun v_a ->
              if not ((match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f) then v_a :: []
              else [])
            !s_areas
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, _, _, f -> f) = "update" then
        begin if
          (let v__new =
             List.concat_map
               (fun v_a ->
                 (if (match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f then
                    ( (match v_q with f, _, _, _ -> f),
                      (match v_a with _, f, _ -> f),
                      match v_q with _, _, f, _ -> f )
                  else v_a)
                 :: [])
               !s_areas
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
          && (let v__new =
                List.concat_map
                  (fun v_a ->
                    (if (match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f then
                       ( (match v_q with f, _, _, _ -> f),
                         (match v_a with _, f, _ -> f),
                         match v_q with _, _, f, _ -> f )
                     else v_a)
                    :: [])
                  !s_areas
              in
              List.fold_left
                (fun v__acc v__r ->
                  if
                    List.length
                      (List.concat_map
                         (fun v__r2 ->
                           if (match v__r2 with _, _, f -> f) = match v__r with _, _, f -> f then v__r2 :: []
                           else [])
                         v__new)
                    = 1
                  then v__acc
                  else false)
                true (List.rev v__new))
          && true
        then begin
          s_areas :=
            List.concat_map
              (fun v_a ->
                (if (match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f then
                   ( (match v_q with f, _, _, _ -> f),
                     (match v_a with _, f, _ -> f),
                     match v_q with _, _, f, _ -> f )
                 else v_a)
                :: [])
              !s_areas
        end
        else begin
          emit
            ( Some
                ("The name "
                ^ (match v_q with _, _, f, _ -> f)
                ^ " ("
                ^ (match
                     List.fold_left
                       (fun v_found v_a -> Some v_a)
                       None
                       (List.rev
                          (List.concat_map
                             (fun v_a ->
                               if (match v_a with _, _, f -> f) = match v_q with _, _, f, _ -> f then
                                 v_a :: []
                               else [])
                             !s_areas))
                   with
                  | None -> ""
                  | Some v_a -> ( match v_a with _, _, f -> f))
                ^ ") is already in use"),
              S0.empty,
              None )
        end
        end
      else
        begin if (match v_q with _, _, _, f -> f) = "floor_removed" then
          begin if
            (let v__new =
               List.concat_map
                 (fun v_a ->
                   (if
                      (Rt.cmp_option String.compare)
                        (match v_a with f, _, _ -> f)
                        (match v_q with f, _, _, _ -> f)
                      = 0
                    then (None, (match v_a with _, f, _ -> f), match v_a with _, _, f -> f)
                    else v_a)
                   :: [])
                 !s_areas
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
            && (let v__new =
                  List.concat_map
                    (fun v_a ->
                      (if
                         (Rt.cmp_option String.compare)
                           (match v_a with f, _, _ -> f)
                           (match v_q with f, _, _, _ -> f)
                         = 0
                       then (None, (match v_a with _, f, _ -> f), match v_a with _, _, f -> f)
                       else v_a)
                      :: [])
                    !s_areas
                in
                List.fold_left
                  (fun v__acc v__r ->
                    if
                      List.length
                        (List.concat_map
                           (fun v__r2 ->
                             if (match v__r2 with _, _, f -> f) = match v__r with _, _, f -> f then
                               v__r2 :: []
                             else [])
                           v__new)
                      = 1
                    then v__acc
                    else false)
                  true (List.rev v__new))
            && true
          then begin
            s_areas :=
              List.concat_map
                (fun v_a ->
                  (if
                     (Rt.cmp_option String.compare)
                       (match v_a with f, _, _ -> f)
                       (match v_q with f, _, _, _ -> f)
                     = 0
                   then (None, (match v_a with _, f, _ -> f), match v_a with _, _, f -> f)
                   else v_a)
                  :: [])
                !s_areas
          end
          else begin
            ()
          end
          end
        else
          begin if (match v_q with _, _, _, f -> f) = "by_id" then begin
            emit
              ( None,
                S0.empty,
                List.fold_left
                  (fun v_found v_a -> Some v_a)
                  None
                  (List.rev
                     (List.concat_map
                        (fun v_a ->
                          if (match v_a with _, f, _ -> f) = match v_q with _, f, _, _ -> f then v_a :: []
                          else [])
                        !s_areas)) )
          end
          else
            begin if (match v_q with _, _, _, f -> f) = "by_name" then begin
              emit
                ( None,
                  S0.empty,
                  List.fold_left
                    (fun v_found v_a -> Some v_a)
                    None
                    (List.rev
                       (List.concat_map
                          (fun v_a ->
                            if (match v_a with _, _, f -> f) = match v_q with _, _, f, _ -> f then v_a :: []
                            else [])
                          !s_areas)) )
            end
            else
              begin if (match v_q with _, _, _, f -> f) = "by_floor" then begin
                emit
                  ( None,
                    S0.of_list
                      (List.concat_map
                         (fun v_a ->
                           if
                             (Rt.cmp_option String.compare)
                               (match v_a with f, _, _ -> f)
                               (match v_q with f, _, _, _ -> f)
                             = 0
                           then (match v_a with _, f, _ -> f) :: []
                           else [])
                         !s_areas),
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
