let init () =
  let s_providers = ref [] in
  s_providers

let step s_providers v_q emit =
  if (match v_q with _, _, _, f -> f) = "add" then
    begin if
      (let v__new =
         ( (match v_q with f, _, _, _ -> f),
           (match v_q with _, f, _, _ -> f),
           match v_q with _, _, f, _ -> f )
         :: !s_providers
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
            :: !s_providers
          in
          List.fold_left
            (fun v__acc v__r ->
              if
                List.length
                  (List.concat_map
                     (fun v__r2 ->
                       if (match v__r2 with f, _, _ -> f) = match v__r with f, _, _ -> f then v__r2 :: []
                       else [])
                     v__new)
                = 1
              then v__acc
              else false)
            true (List.rev v__new))
      && true
    then begin
      s_providers :=
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, f, _, _ -> f),
          match v_q with _, _, f, _ -> f )
        :: !s_providers
    end
    else
      begin if
        match
          List.fold_left
            (fun v_found v_p -> Some v_p)
            None
            (List.rev
               (List.concat_map
                  (fun v_p ->
                    if (match v_p with f, _, _ -> f) = match v_q with f, _, _, _ -> f then v_p :: []
                    else [])
                  !s_providers))
        with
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
        (let v__new =
           List.concat_map
             (fun v_p ->
               (if (match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f then
                  ( (match v_q with f, _, _, _ -> f),
                    (match v_p with _, f, _ -> f),
                    match v_p with _, _, f -> f )
                else v_p)
               :: [])
             !s_providers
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
                (fun v_p ->
                  (if (match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f then
                     ( (match v_q with f, _, _, _ -> f),
                       (match v_p with _, f, _ -> f),
                       match v_p with _, _, f -> f )
                   else v_p)
                  :: [])
                !s_providers
            in
            List.fold_left
              (fun v__acc v__r ->
                if
                  List.length
                    (List.concat_map
                       (fun v__r2 ->
                         if (match v__r2 with f, _, _ -> f) = match v__r with f, _, _ -> f then v__r2 :: []
                         else [])
                       v__new)
                  = 1
                then v__acc
                else false)
              true (List.rev v__new))
        && true
      then begin
        s_providers :=
          List.concat_map
            (fun v_p ->
              (if (match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f then
                 ( (match v_q with f, _, _, _ -> f),
                   (match v_p with _, f, _ -> f),
                   match v_p with _, _, f -> f )
               else v_p)
              :: [])
            !s_providers
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, _, _, f -> f) = "remove" then
        begin if
          (let v__new =
             List.concat_map
               (fun v_p ->
                 if not ((match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f) then v_p :: []
                 else [])
               !s_providers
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
                  (fun v_p ->
                    if not ((match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f) then v_p :: []
                    else [])
                  !s_providers
              in
              List.fold_left
                (fun v__acc v__r ->
                  if
                    List.length
                      (List.concat_map
                         (fun v__r2 ->
                           if (match v__r2 with f, _, _ -> f) = match v__r with f, _, _ -> f then v__r2 :: []
                           else [])
                         v__new)
                    = 1
                  then v__acc
                  else false)
                true (List.rev v__new))
          && true
        then begin
          s_providers :=
            List.concat_map
              (fun v_p ->
                if not ((match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f) then v_p :: []
                else [])
              !s_providers
        end
        else begin
          ()
        end
        end
      else
        begin if (match v_q with _, _, _, f -> f) = "by_id" then begin
          emit
            ( None,
              List.fold_left
                (fun v_found v_p -> Some v_p)
                None
                (List.rev
                   (List.concat_map
                      (fun v_p ->
                        if (match v_p with _, f, _ -> f) = match v_q with _, f, _, _ -> f then v_p :: []
                        else [])
                      !s_providers)) )
        end
        else
          begin if (match v_q with _, _, _, f -> f) = "by_alias" then begin
            emit
              ( None,
                List.fold_left
                  (fun v_found v_p -> Some v_p)
                  None
                  (List.rev
                     (List.concat_map
                        (fun v_p ->
                          if (match v_p with f, _, _ -> f) = match v_q with f, _, _, _ -> f then v_p :: []
                          else [])
                        !s_providers)) )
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
