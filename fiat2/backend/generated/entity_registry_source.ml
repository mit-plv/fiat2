module K0 = struct
  type t = string

  let compare = String.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = string option * string

  let compare =
   fun (a0, a1) (b0, b1) ->
    match (Rt.cmp_option String.compare) a0 b0 with 0 -> String.compare a1 b1 | c -> c
end

module M1 = Map.Make (K1)
module S1 = Set.Make (K1)

module K2 = struct
  type t = string * string

  let compare = fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> String.compare a1 b1 | c -> c
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

type query =
  string option
  * string option
  * string
  * string option
  * string
  * string
  * string
  * string
  * string
  * string
  * string

type answer =
  string option
  * string option
  * S0.t
  * (string option * string option * string option * string * string * string * string) option

let init () =
  let s_config_entries = ref [] in
  let s_devices = ref [] in
  let s_entities = ref [] in
  (s_config_entries, s_devices, s_entities)

let step (s_config_entries, s_devices, s_entities) (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "add_config_entry" then
    begin if
      (let v__new =
         ( (match v_q with _, _, _, _, _, _, f, _, _, _, _ -> f),
           match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f )
         :: !s_config_entries
       in
       List.fold_left
         (fun v__acc v__r ->
           if
             match match v__r with _, f, _, _, _, _, _ -> f with
             | None -> true
             | Some v__k ->
                 not
                   ((M2.compare Int.compare)
                      (M2.fold
                         (fun v__c n acc ->
                           M2.union
                             (fun _ a b -> Some (a + b))
                             acc
                             (M2.map
                                (fun k -> k * n)
                                (if (match v__c with _, f -> f) = v__k then M2.update v__c Rt.incr M2.empty
                                 else M2.empty)))
                         (List.fold_left (fun b v -> M2.update v Rt.incr b) M2.empty v__new)
                         M2.empty)
                      M2.empty
                   = 0)
           then v__acc
           else false)
         true (List.rev !s_entities))
      && (let v__new =
            ( (match v_q with _, _, _, _, _, _, f, _, _, _, _ -> f),
              match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f )
            :: !s_config_entries
          in
          List.fold_left
            (fun v__acc v__r ->
              if
                List.length
                  (List.concat_map
                     (fun v__r2 ->
                       if (match v__r2 with _, f -> f) = match v__r with _, f -> f then v__r2 :: []
                       else [])
                     v__new)
                = 1
              then v__acc
              else false)
            true (List.rev v__new))
      && true
    then begin
      s_config_entries :=
        ( (match v_q with _, _, _, _, _, _, f, _, _, _, _ -> f),
          match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f )
        :: !s_config_entries
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "remove_config_entry" then begin
      if
        (let v__new =
           List.concat_map
             (fun v_e ->
               if
                 not
                   ((Rt.cmp_option String.compare)
                      (match v_e with _, f, _, _, _, _, _ -> f)
                      (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                   = 0)
               then v_e :: []
               else [])
             !s_entities
         in
         List.fold_left
           (fun v__acc v__r ->
             if
               List.length
                 (List.concat_map
                    (fun v__r2 ->
                      if
                        (match v__r2 with _, _, _, _, f, _, _ -> f)
                        = match v__r with _, _, _, _, f, _, _ -> f
                      then v__r2 :: []
                      else [])
                    v__new)
               = 1
             then v__acc
             else false)
           true (List.rev v__new))
        && (let v__new =
              List.concat_map
                (fun v_e ->
                  if
                    not
                      ((Rt.cmp_option String.compare)
                         (match v_e with _, f, _, _, _, _, _ -> f)
                         (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                      = 0)
                  then v_e :: []
                  else [])
                !s_entities
            in
            List.fold_left
              (fun v__acc v__r ->
                if
                  List.length
                    (List.concat_map
                       (fun v__r2 ->
                         if
                           ((match v__r2 with _, _, _, f, _, _, _ -> f)
                           = match v__r with _, _, _, f, _, _, _ -> f)
                           && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                              = match v__r with _, _, _, _, _, f, _ -> f)
                           && (match v__r2 with _, _, _, _, _, _, f -> f)
                              = match v__r with _, _, _, _, _, _, f -> f
                         then v__r2 :: []
                         else [])
                       v__new)
                  = 1
                then v__acc
                else false)
              true (List.rev v__new))
        && (let v__new =
              List.concat_map
                (fun v_e ->
                  if
                    not
                      ((Rt.cmp_option String.compare)
                         (match v_e with _, f, _, _, _, _, _ -> f)
                         (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                      = 0)
                  then v_e :: []
                  else [])
                !s_entities
            in
            List.fold_left
              (fun v__acc v__r ->
                if
                  match match v__r with _, f, _, _, _, _, _ -> f with
                  | None -> true
                  | Some v__k ->
                      not
                        ((M2.compare Int.compare)
                           (M2.fold
                              (fun v__c n acc ->
                                M2.union
                                  (fun _ a b -> Some (a + b))
                                  acc
                                  (M2.map
                                     (fun k -> k * n)
                                     (if (match v__c with _, f -> f) = v__k then
                                        M2.update v__c Rt.incr M2.empty
                                      else M2.empty)))
                              (List.fold_left (fun b v -> M2.update v Rt.incr b) M2.empty !s_config_entries)
                              M2.empty)
                           M2.empty
                        = 0)
                then v__acc
                else false)
              true (List.rev v__new))
        && (let v__new =
              List.concat_map
                (fun v_e ->
                  if
                    not
                      ((Rt.cmp_option String.compare)
                         (match v_e with _, f, _, _, _, _, _ -> f)
                         (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                      = 0)
                  then v_e :: []
                  else [])
                !s_entities
            in
            List.fold_left
              (fun v__acc v__r ->
                if
                  match match v__r with _, _, f, _, _, _, _ -> f with
                  | None -> true
                  | Some v__k ->
                      not
                        ((M1.compare Int.compare)
                           (M1.fold
                              (fun v__c n acc ->
                                M1.union
                                  (fun _ a b -> Some (a + b))
                                  acc
                                  (M1.map
                                     (fun k -> k * n)
                                     (if (match v__c with _, f -> f) = v__k then
                                        M1.update v__c Rt.incr M1.empty
                                      else M1.empty)))
                              (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty !s_devices)
                              M1.empty)
                           M1.empty
                        = 0)
                then v__acc
                else false)
              true (List.rev v__new))
        && true
      then begin
        s_entities :=
          List.concat_map
            (fun v_e ->
              if
                not
                  ((Rt.cmp_option String.compare)
                     (match v_e with _, f, _, _, _, _, _ -> f)
                     (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                  = 0)
              then v_e :: []
              else [])
            !s_entities
      end
      else begin
        ()
      end;
      if
        (let v__new =
           List.concat_map
             (fun v_c ->
               if not ((match v_c with _, f -> f) = match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f)
               then v_c :: []
               else [])
             !s_config_entries
         in
         List.fold_left
           (fun v__acc v__r ->
             if
               match match v__r with _, f, _, _, _, _, _ -> f with
               | None -> true
               | Some v__k ->
                   not
                     ((M2.compare Int.compare)
                        (M2.fold
                           (fun v__c n acc ->
                             M2.union
                               (fun _ a b -> Some (a + b))
                               acc
                               (M2.map
                                  (fun k -> k * n)
                                  (if (match v__c with _, f -> f) = v__k then M2.update v__c Rt.incr M2.empty
                                   else M2.empty)))
                           (List.fold_left (fun b v -> M2.update v Rt.incr b) M2.empty v__new)
                           M2.empty)
                        M2.empty
                     = 0)
             then v__acc
             else false)
           true (List.rev !s_entities))
        && (let v__new =
              List.concat_map
                (fun v_c ->
                  if not ((match v_c with _, f -> f) = match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f)
                  then v_c :: []
                  else [])
                !s_config_entries
            in
            List.fold_left
              (fun v__acc v__r ->
                if
                  List.length
                    (List.concat_map
                       (fun v__r2 ->
                         if (match v__r2 with _, f -> f) = match v__r with _, f -> f then v__r2 :: []
                         else [])
                       v__new)
                  = 1
                then v__acc
                else false)
              true (List.rev v__new))
        && true
      then begin
        s_config_entries :=
          List.concat_map
            (fun v_c ->
              if not ((match v_c with _, f -> f) = match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f)
              then v_c :: []
              else [])
            !s_config_entries
      end
      else begin
        ()
      end
    end
    else
      begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "add_device" then
        begin if
          (let v__new =
             ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
               match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f )
             :: !s_devices
           in
           List.fold_left
             (fun v__acc v__r ->
               if
                 match match v__r with _, _, f, _, _, _, _ -> f with
                 | None -> true
                 | Some v__k ->
                     not
                       ((M1.compare Int.compare)
                          (M1.fold
                             (fun v__c n acc ->
                               M1.union
                                 (fun _ a b -> Some (a + b))
                                 acc
                                 (M1.map
                                    (fun k -> k * n)
                                    (if (match v__c with _, f -> f) = v__k then
                                       M1.update v__c Rt.incr M1.empty
                                     else M1.empty)))
                             (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty v__new)
                             M1.empty)
                          M1.empty
                       = 0)
               then v__acc
               else false)
             true (List.rev !s_entities))
          && (let v__new =
                ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                  match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f )
                :: !s_devices
              in
              List.fold_left
                (fun v__acc v__r ->
                  if
                    List.length
                      (List.concat_map
                         (fun v__r2 ->
                           if (match v__r2 with _, f -> f) = match v__r with _, f -> f then v__r2 :: []
                           else [])
                         v__new)
                    = 1
                  then v__acc
                  else false)
                true (List.rev v__new))
          && true
        then begin
          s_devices :=
            ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
              match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f )
            :: !s_devices
        end
        else begin
          ()
        end
        end
      else
        begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "move_device" then
          begin if
            (let v__new =
               List.concat_map
                 (fun v_d ->
                   (if (match v_d with _, f -> f) = match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f
                    then ((match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f), match v_d with _, f -> f)
                    else v_d)
                   :: [])
                 !s_devices
             in
             List.fold_left
               (fun v__acc v__r ->
                 if
                   match match v__r with _, _, f, _, _, _, _ -> f with
                   | None -> true
                   | Some v__k ->
                       not
                         ((M1.compare Int.compare)
                            (M1.fold
                               (fun v__c n acc ->
                                 M1.union
                                   (fun _ a b -> Some (a + b))
                                   acc
                                   (M1.map
                                      (fun k -> k * n)
                                      (if (match v__c with _, f -> f) = v__k then
                                         M1.update v__c Rt.incr M1.empty
                                       else M1.empty)))
                               (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty v__new)
                               M1.empty)
                            M1.empty
                         = 0)
                 then v__acc
                 else false)
               true (List.rev !s_entities))
            && (let v__new =
                  List.concat_map
                    (fun v_d ->
                      (if (match v_d with _, f -> f) = match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f
                       then
                         ((match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f), match v_d with _, f -> f)
                       else v_d)
                      :: [])
                    !s_devices
                in
                List.fold_left
                  (fun v__acc v__r ->
                    if
                      List.length
                        (List.concat_map
                           (fun v__r2 ->
                             if (match v__r2 with _, f -> f) = match v__r with _, f -> f then v__r2 :: []
                             else [])
                           v__new)
                      = 1
                    then v__acc
                    else false)
                  true (List.rev v__new))
            && true
          then begin
            s_devices :=
              List.concat_map
                (fun v_d ->
                  (if (match v_d with _, f -> f) = match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f
                   then ((match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f), match v_d with _, f -> f)
                   else v_d)
                  :: [])
                !s_devices
          end
          else begin
            ()
          end
          end
        else
          begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "create" then
            begin if
              (let v__new =
                 ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                   (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                   match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                 :: !s_entities
               in
               List.fold_left
                 (fun v__acc v__r ->
                   if
                     List.length
                       (List.concat_map
                          (fun v__r2 ->
                            if
                              (match v__r2 with _, _, _, _, f, _, _ -> f)
                              = match v__r with _, _, _, _, f, _, _ -> f
                            then v__r2 :: []
                            else [])
                          v__new)
                     = 1
                   then v__acc
                   else false)
                 true (List.rev v__new))
              && (let v__new =
                    ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                      match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                    :: !s_entities
                  in
                  List.fold_left
                    (fun v__acc v__r ->
                      if
                        List.length
                          (List.concat_map
                             (fun v__r2 ->
                               if
                                 ((match v__r2 with _, _, _, f, _, _, _ -> f)
                                 = match v__r with _, _, _, f, _, _, _ -> f)
                                 && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                                    = match v__r with _, _, _, _, _, f, _ -> f)
                                 && (match v__r2 with _, _, _, _, _, _, f -> f)
                                    = match v__r with _, _, _, _, _, _, f -> f
                               then v__r2 :: []
                               else [])
                             v__new)
                        = 1
                      then v__acc
                      else false)
                    true (List.rev v__new))
              && (let v__new =
                    ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                      match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                    :: !s_entities
                  in
                  List.fold_left
                    (fun v__acc v__r ->
                      if
                        match match v__r with _, f, _, _, _, _, _ -> f with
                        | None -> true
                        | Some v__k ->
                            not
                              ((M2.compare Int.compare)
                                 (M2.fold
                                    (fun v__c n acc ->
                                      M2.union
                                        (fun _ a b -> Some (a + b))
                                        acc
                                        (M2.map
                                           (fun k -> k * n)
                                           (if (match v__c with _, f -> f) = v__k then
                                              M2.update v__c Rt.incr M2.empty
                                            else M2.empty)))
                                    (List.fold_left
                                       (fun b v -> M2.update v Rt.incr b)
                                       M2.empty !s_config_entries)
                                    M2.empty)
                                 M2.empty
                              = 0)
                      then v__acc
                      else false)
                    true (List.rev v__new))
              && (let v__new =
                    ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                      match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                    :: !s_entities
                  in
                  List.fold_left
                    (fun v__acc v__r ->
                      if
                        match match v__r with _, _, f, _, _, _, _ -> f with
                        | None -> true
                        | Some v__k ->
                            not
                              ((M1.compare Int.compare)
                                 (M1.fold
                                    (fun v__c n acc ->
                                      M1.union
                                        (fun _ a b -> Some (a + b))
                                        acc
                                        (M1.map
                                           (fun k -> k * n)
                                           (if (match v__c with _, f -> f) = v__k then
                                              M1.update v__c Rt.incr M1.empty
                                            else M1.empty)))
                                    (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty !s_devices)
                                    M1.empty)
                                 M1.empty
                              = 0)
                      then v__acc
                      else false)
                    true (List.rev v__new))
              && true
            then begin
              s_entities :=
                ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                  (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                  match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                :: !s_entities
            end
            else begin
              emit
                (match
                   List.fold_left
                     (fun v_found v_e -> Some (match v_e with _, _, _, _, f, _, _ -> f))
                     None
                     (List.rev
                        (List.concat_map
                           (fun v_e ->
                             if
                               ((match v_e with _, _, _, f, _, _, _ -> f)
                               = match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f)
                               && ((match v_e with _, _, _, _, _, f, _ -> f)
                                  = match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f)
                               && (match v_e with _, _, _, _, _, _, f -> f)
                                  = match v_q with _, _, _, _, _, _, _, _, _, _, f -> f
                             then v_e :: []
                             else [])
                           !s_entities))
                 with
                | None ->
                    ( Some
                        (if
                           match
                             List.fold_left
                               (fun v_found v_e -> Some v_e)
                               None
                               (List.rev
                                  (List.concat_map
                                     (fun v_e ->
                                       if
                                         (match v_e with _, _, _, _, f, _, _ -> f)
                                         = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                                       then v_e :: []
                                       else [])
                                     !s_entities))
                           with
                           | None -> false
                           | Some v__ -> true
                         then "Entity with this ID is already registered"
                         else if
                           match match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f with
                           | None -> false
                           | Some v__k ->
                               not
                                 (match
                                    List.fold_left
                                      (fun v_found v_e -> Some v_e)
                                      None
                                      (List.rev
                                         (List.concat_map
                                            (fun v_c ->
                                              if (match v_c with _, f -> f) = v__k then v_c :: [] else [])
                                            !s_config_entries))
                                  with
                                 | None -> false
                                 | Some v__ -> true)
                         then
                           "Can't link entity to unknown config entry "
                           ^
                           match match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f with
                           | None -> ""
                           | Some v__s -> v__s
                         else
                           "Device "
                           ^ (match match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f with
                             | None -> ""
                             | Some v__s -> v__s)
                           ^ " does not exist"),
                      None,
                      S0.empty,
                      None )
                | Some v__id -> (None, Some v__id, S0.empty, None))
            end
            end
          else
            begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "update" then
              begin if
                (let v__new =
                   List.concat_map
                     (fun v_e ->
                       (if
                          (match v_e with _, _, _, _, f, _, _ -> f)
                          = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                        then
                          ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                            (match v_e with _, f, _, _, _, _, _ -> f),
                            (match v_e with _, _, f, _, _, _, _ -> f),
                            (match v_e with _, _, _, f, _, _, _ -> f),
                            (match v_e with _, _, _, _, f, _, _ -> f),
                            (match v_e with _, _, _, _, _, f, _ -> f),
                            match v_e with _, _, _, _, _, _, f -> f )
                        else v_e)
                       :: [])
                     !s_entities
                 in
                 List.fold_left
                   (fun v__acc v__r ->
                     if
                       List.length
                         (List.concat_map
                            (fun v__r2 ->
                              if
                                (match v__r2 with _, _, _, _, f, _, _ -> f)
                                = match v__r with _, _, _, _, f, _, _ -> f
                              then v__r2 :: []
                              else [])
                            v__new)
                       = 1
                     then v__acc
                     else false)
                   true (List.rev v__new))
                && (let v__new =
                      List.concat_map
                        (fun v_e ->
                          (if
                             (match v_e with _, _, _, _, f, _, _ -> f)
                             = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                           then
                             ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                               (match v_e with _, f, _, _, _, _, _ -> f),
                               (match v_e with _, _, f, _, _, _, _ -> f),
                               (match v_e with _, _, _, f, _, _, _ -> f),
                               (match v_e with _, _, _, _, f, _, _ -> f),
                               (match v_e with _, _, _, _, _, f, _ -> f),
                               match v_e with _, _, _, _, _, _, f -> f )
                           else v_e)
                          :: [])
                        !s_entities
                    in
                    List.fold_left
                      (fun v__acc v__r ->
                        if
                          List.length
                            (List.concat_map
                               (fun v__r2 ->
                                 if
                                   ((match v__r2 with _, _, _, f, _, _, _ -> f)
                                   = match v__r with _, _, _, f, _, _, _ -> f)
                                   && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                                      = match v__r with _, _, _, _, _, f, _ -> f)
                                   && (match v__r2 with _, _, _, _, _, _, f -> f)
                                      = match v__r with _, _, _, _, _, _, f -> f
                                 then v__r2 :: []
                                 else [])
                               v__new)
                          = 1
                        then v__acc
                        else false)
                      true (List.rev v__new))
                && (let v__new =
                      List.concat_map
                        (fun v_e ->
                          (if
                             (match v_e with _, _, _, _, f, _, _ -> f)
                             = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                           then
                             ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                               (match v_e with _, f, _, _, _, _, _ -> f),
                               (match v_e with _, _, f, _, _, _, _ -> f),
                               (match v_e with _, _, _, f, _, _, _ -> f),
                               (match v_e with _, _, _, _, f, _, _ -> f),
                               (match v_e with _, _, _, _, _, f, _ -> f),
                               match v_e with _, _, _, _, _, _, f -> f )
                           else v_e)
                          :: [])
                        !s_entities
                    in
                    List.fold_left
                      (fun v__acc v__r ->
                        if
                          match match v__r with _, f, _, _, _, _, _ -> f with
                          | None -> true
                          | Some v__k ->
                              not
                                ((M2.compare Int.compare)
                                   (M2.fold
                                      (fun v__c n acc ->
                                        M2.union
                                          (fun _ a b -> Some (a + b))
                                          acc
                                          (M2.map
                                             (fun k -> k * n)
                                             (if (match v__c with _, f -> f) = v__k then
                                                M2.update v__c Rt.incr M2.empty
                                              else M2.empty)))
                                      (List.fold_left
                                         (fun b v -> M2.update v Rt.incr b)
                                         M2.empty !s_config_entries)
                                      M2.empty)
                                   M2.empty
                                = 0)
                        then v__acc
                        else false)
                      true (List.rev v__new))
                && (let v__new =
                      List.concat_map
                        (fun v_e ->
                          (if
                             (match v_e with _, _, _, _, f, _, _ -> f)
                             = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                           then
                             ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                               (match v_e with _, f, _, _, _, _, _ -> f),
                               (match v_e with _, _, f, _, _, _, _ -> f),
                               (match v_e with _, _, _, f, _, _, _ -> f),
                               (match v_e with _, _, _, _, f, _, _ -> f),
                               (match v_e with _, _, _, _, _, f, _ -> f),
                               match v_e with _, _, _, _, _, _, f -> f )
                           else v_e)
                          :: [])
                        !s_entities
                    in
                    List.fold_left
                      (fun v__acc v__r ->
                        if
                          match match v__r with _, _, f, _, _, _, _ -> f with
                          | None -> true
                          | Some v__k ->
                              not
                                ((M1.compare Int.compare)
                                   (M1.fold
                                      (fun v__c n acc ->
                                        M1.union
                                          (fun _ a b -> Some (a + b))
                                          acc
                                          (M1.map
                                             (fun k -> k * n)
                                             (if (match v__c with _, f -> f) = v__k then
                                                M1.update v__c Rt.incr M1.empty
                                              else M1.empty)))
                                      (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty !s_devices)
                                      M1.empty)
                                   M1.empty
                                = 0)
                        then v__acc
                        else false)
                      true (List.rev v__new))
                && true
              then begin
                s_entities :=
                  List.concat_map
                    (fun v_e ->
                      (if
                         (match v_e with _, _, _, _, f, _, _ -> f)
                         = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                       then
                         ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                           (match v_e with _, f, _, _, _, _, _ -> f),
                           (match v_e with _, _, f, _, _, _, _ -> f),
                           (match v_e with _, _, _, f, _, _, _ -> f),
                           (match v_e with _, _, _, _, f, _, _ -> f),
                           (match v_e with _, _, _, _, _, f, _ -> f),
                           match v_e with _, _, _, _, _, _, f -> f )
                       else v_e)
                      :: [])
                    !s_entities
              end
              else begin
                ()
              end
              end
            else
              begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "remove" then
                begin if
                  (let v__new =
                     List.concat_map
                       (fun v_e ->
                         if
                           not
                             ((match v_e with _, _, _, _, f, _, _ -> f)
                             = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                         then v_e :: []
                         else [])
                       !s_entities
                   in
                   List.fold_left
                     (fun v__acc v__r ->
                       if
                         List.length
                           (List.concat_map
                              (fun v__r2 ->
                                if
                                  (match v__r2 with _, _, _, _, f, _, _ -> f)
                                  = match v__r with _, _, _, _, f, _, _ -> f
                                then v__r2 :: []
                                else [])
                              v__new)
                         = 1
                       then v__acc
                       else false)
                     true (List.rev v__new))
                  && (let v__new =
                        List.concat_map
                          (fun v_e ->
                            if
                              not
                                ((match v_e with _, _, _, _, f, _, _ -> f)
                                = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                            then v_e :: []
                            else [])
                          !s_entities
                      in
                      List.fold_left
                        (fun v__acc v__r ->
                          if
                            List.length
                              (List.concat_map
                                 (fun v__r2 ->
                                   if
                                     ((match v__r2 with _, _, _, f, _, _, _ -> f)
                                     = match v__r with _, _, _, f, _, _, _ -> f)
                                     && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                                        = match v__r with _, _, _, _, _, f, _ -> f)
                                     && (match v__r2 with _, _, _, _, _, _, f -> f)
                                        = match v__r with _, _, _, _, _, _, f -> f
                                   then v__r2 :: []
                                   else [])
                                 v__new)
                            = 1
                          then v__acc
                          else false)
                        true (List.rev v__new))
                  && (let v__new =
                        List.concat_map
                          (fun v_e ->
                            if
                              not
                                ((match v_e with _, _, _, _, f, _, _ -> f)
                                = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                            then v_e :: []
                            else [])
                          !s_entities
                      in
                      List.fold_left
                        (fun v__acc v__r ->
                          if
                            match match v__r with _, f, _, _, _, _, _ -> f with
                            | None -> true
                            | Some v__k ->
                                not
                                  ((M2.compare Int.compare)
                                     (M2.fold
                                        (fun v__c n acc ->
                                          M2.union
                                            (fun _ a b -> Some (a + b))
                                            acc
                                            (M2.map
                                               (fun k -> k * n)
                                               (if (match v__c with _, f -> f) = v__k then
                                                  M2.update v__c Rt.incr M2.empty
                                                else M2.empty)))
                                        (List.fold_left
                                           (fun b v -> M2.update v Rt.incr b)
                                           M2.empty !s_config_entries)
                                        M2.empty)
                                     M2.empty
                                  = 0)
                          then v__acc
                          else false)
                        true (List.rev v__new))
                  && (let v__new =
                        List.concat_map
                          (fun v_e ->
                            if
                              not
                                ((match v_e with _, _, _, _, f, _, _ -> f)
                                = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                            then v_e :: []
                            else [])
                          !s_entities
                      in
                      List.fold_left
                        (fun v__acc v__r ->
                          if
                            match match v__r with _, _, f, _, _, _, _ -> f with
                            | None -> true
                            | Some v__k ->
                                not
                                  ((M1.compare Int.compare)
                                     (M1.fold
                                        (fun v__c n acc ->
                                          M1.union
                                            (fun _ a b -> Some (a + b))
                                            acc
                                            (M1.map
                                               (fun k -> k * n)
                                               (if (match v__c with _, f -> f) = v__k then
                                                  M1.update v__c Rt.incr M1.empty
                                                else M1.empty)))
                                        (List.fold_left
                                           (fun b v -> M1.update v Rt.incr b)
                                           M1.empty !s_devices)
                                        M1.empty)
                                     M1.empty
                                  = 0)
                          then v__acc
                          else false)
                        true (List.rev v__new))
                  && true
                then begin
                  s_entities :=
                    List.concat_map
                      (fun v_e ->
                        if
                          not
                            ((match v_e with _, _, _, _, f, _, _ -> f)
                            = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                        then v_e :: []
                        else [])
                      !s_entities
                end
                else begin
                  ()
                end
                end
              else
                begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "area_removed" then begin
                  if
                    (let v__new =
                       List.concat_map
                         (fun v_d ->
                           (if
                              (Rt.cmp_option String.compare)
                                (match v_d with f, _ -> f)
                                (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                              = 0
                            then (None, match v_d with _, f -> f)
                            else v_d)
                           :: [])
                         !s_devices
                     in
                     List.fold_left
                       (fun v__acc v__r ->
                         if
                           match match v__r with _, _, f, _, _, _, _ -> f with
                           | None -> true
                           | Some v__k ->
                               not
                                 ((M1.compare Int.compare)
                                    (M1.fold
                                       (fun v__c n acc ->
                                         M1.union
                                           (fun _ a b -> Some (a + b))
                                           acc
                                           (M1.map
                                              (fun k -> k * n)
                                              (if (match v__c with _, f -> f) = v__k then
                                                 M1.update v__c Rt.incr M1.empty
                                               else M1.empty)))
                                       (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty v__new)
                                       M1.empty)
                                    M1.empty
                                 = 0)
                         then v__acc
                         else false)
                       true (List.rev !s_entities))
                    && (let v__new =
                          List.concat_map
                            (fun v_d ->
                              (if
                                 (Rt.cmp_option String.compare)
                                   (match v_d with f, _ -> f)
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                 = 0
                               then (None, match v_d with _, f -> f)
                               else v_d)
                              :: [])
                            !s_devices
                        in
                        List.fold_left
                          (fun v__acc v__r ->
                            if
                              List.length
                                (List.concat_map
                                   (fun v__r2 ->
                                     if (match v__r2 with _, f -> f) = match v__r with _, f -> f then
                                       v__r2 :: []
                                     else [])
                                   v__new)
                              = 1
                            then v__acc
                            else false)
                          true (List.rev v__new))
                    && true
                  then begin
                    s_devices :=
                      List.concat_map
                        (fun v_d ->
                          (if
                             (Rt.cmp_option String.compare)
                               (match v_d with f, _ -> f)
                               (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                             = 0
                           then (None, match v_d with _, f -> f)
                           else v_d)
                          :: [])
                        !s_devices
                  end
                  else begin
                    ()
                  end;
                  if
                    (let v__new =
                       List.concat_map
                         (fun v_e ->
                           (if
                              (Rt.cmp_option String.compare)
                                (match v_e with f, _, _, _, _, _, _ -> f)
                                (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                              = 0
                            then
                              ( None,
                                (match v_e with _, f, _, _, _, _, _ -> f),
                                (match v_e with _, _, f, _, _, _, _ -> f),
                                (match v_e with _, _, _, f, _, _, _ -> f),
                                (match v_e with _, _, _, _, f, _, _ -> f),
                                (match v_e with _, _, _, _, _, f, _ -> f),
                                match v_e with _, _, _, _, _, _, f -> f )
                            else v_e)
                           :: [])
                         !s_entities
                     in
                     List.fold_left
                       (fun v__acc v__r ->
                         if
                           List.length
                             (List.concat_map
                                (fun v__r2 ->
                                  if
                                    (match v__r2 with _, _, _, _, f, _, _ -> f)
                                    = match v__r with _, _, _, _, f, _, _ -> f
                                  then v__r2 :: []
                                  else [])
                                v__new)
                           = 1
                         then v__acc
                         else false)
                       true (List.rev v__new))
                    && (let v__new =
                          List.concat_map
                            (fun v_e ->
                              (if
                                 (Rt.cmp_option String.compare)
                                   (match v_e with f, _, _, _, _, _, _ -> f)
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                 = 0
                               then
                                 ( None,
                                   (match v_e with _, f, _, _, _, _, _ -> f),
                                   (match v_e with _, _, f, _, _, _, _ -> f),
                                   (match v_e with _, _, _, f, _, _, _ -> f),
                                   (match v_e with _, _, _, _, f, _, _ -> f),
                                   (match v_e with _, _, _, _, _, f, _ -> f),
                                   match v_e with _, _, _, _, _, _, f -> f )
                               else v_e)
                              :: [])
                            !s_entities
                        in
                        List.fold_left
                          (fun v__acc v__r ->
                            if
                              List.length
                                (List.concat_map
                                   (fun v__r2 ->
                                     if
                                       ((match v__r2 with _, _, _, f, _, _, _ -> f)
                                       = match v__r with _, _, _, f, _, _, _ -> f)
                                       && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                                          = match v__r with _, _, _, _, _, f, _ -> f)
                                       && (match v__r2 with _, _, _, _, _, _, f -> f)
                                          = match v__r with _, _, _, _, _, _, f -> f
                                     then v__r2 :: []
                                     else [])
                                   v__new)
                              = 1
                            then v__acc
                            else false)
                          true (List.rev v__new))
                    && (let v__new =
                          List.concat_map
                            (fun v_e ->
                              (if
                                 (Rt.cmp_option String.compare)
                                   (match v_e with f, _, _, _, _, _, _ -> f)
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                 = 0
                               then
                                 ( None,
                                   (match v_e with _, f, _, _, _, _, _ -> f),
                                   (match v_e with _, _, f, _, _, _, _ -> f),
                                   (match v_e with _, _, _, f, _, _, _ -> f),
                                   (match v_e with _, _, _, _, f, _, _ -> f),
                                   (match v_e with _, _, _, _, _, f, _ -> f),
                                   match v_e with _, _, _, _, _, _, f -> f )
                               else v_e)
                              :: [])
                            !s_entities
                        in
                        List.fold_left
                          (fun v__acc v__r ->
                            if
                              match match v__r with _, f, _, _, _, _, _ -> f with
                              | None -> true
                              | Some v__k ->
                                  not
                                    ((M2.compare Int.compare)
                                       (M2.fold
                                          (fun v__c n acc ->
                                            M2.union
                                              (fun _ a b -> Some (a + b))
                                              acc
                                              (M2.map
                                                 (fun k -> k * n)
                                                 (if (match v__c with _, f -> f) = v__k then
                                                    M2.update v__c Rt.incr M2.empty
                                                  else M2.empty)))
                                          (List.fold_left
                                             (fun b v -> M2.update v Rt.incr b)
                                             M2.empty !s_config_entries)
                                          M2.empty)
                                       M2.empty
                                    = 0)
                            then v__acc
                            else false)
                          true (List.rev v__new))
                    && (let v__new =
                          List.concat_map
                            (fun v_e ->
                              (if
                                 (Rt.cmp_option String.compare)
                                   (match v_e with f, _, _, _, _, _, _ -> f)
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                 = 0
                               then
                                 ( None,
                                   (match v_e with _, f, _, _, _, _, _ -> f),
                                   (match v_e with _, _, f, _, _, _, _ -> f),
                                   (match v_e with _, _, _, f, _, _, _ -> f),
                                   (match v_e with _, _, _, _, f, _, _ -> f),
                                   (match v_e with _, _, _, _, _, f, _ -> f),
                                   match v_e with _, _, _, _, _, _, f -> f )
                               else v_e)
                              :: [])
                            !s_entities
                        in
                        List.fold_left
                          (fun v__acc v__r ->
                            if
                              match match v__r with _, _, f, _, _, _, _ -> f with
                              | None -> true
                              | Some v__k ->
                                  not
                                    ((M1.compare Int.compare)
                                       (M1.fold
                                          (fun v__c n acc ->
                                            M1.union
                                              (fun _ a b -> Some (a + b))
                                              acc
                                              (M1.map
                                                 (fun k -> k * n)
                                                 (if (match v__c with _, f -> f) = v__k then
                                                    M1.update v__c Rt.incr M1.empty
                                                  else M1.empty)))
                                          (List.fold_left
                                             (fun b v -> M1.update v Rt.incr b)
                                             M1.empty !s_devices)
                                          M1.empty)
                                       M1.empty
                                    = 0)
                            then v__acc
                            else false)
                          true (List.rev v__new))
                    && true
                  then begin
                    s_entities :=
                      List.concat_map
                        (fun v_e ->
                          (if
                             (Rt.cmp_option String.compare)
                               (match v_e with f, _, _, _, _, _, _ -> f)
                               (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                             = 0
                           then
                             ( None,
                               (match v_e with _, f, _, _, _, _, _ -> f),
                               (match v_e with _, _, f, _, _, _, _ -> f),
                               (match v_e with _, _, _, f, _, _, _ -> f),
                               (match v_e with _, _, _, _, f, _, _ -> f),
                               (match v_e with _, _, _, _, _, f, _ -> f),
                               match v_e with _, _, _, _, _, _, f -> f )
                           else v_e)
                          :: [])
                        !s_entities
                  end
                  else begin
                    ()
                  end
                end
                else
                  begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "device_removed" then begin
                    if
                      (let v__new =
                         List.concat_map
                           (fun v_e ->
                             if
                               not
                                 ((Rt.cmp_option String.compare)
                                    (match v_e with _, _, f, _, _, _, _ -> f)
                                    (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                  = 0
                                 && (Rt.cmp_option String.compare)
                                      (match v_e with _, f, _, _, _, _, _ -> f)
                                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                    = 0)
                             then v_e :: []
                             else [])
                           !s_entities
                       in
                       List.fold_left
                         (fun v__acc v__r ->
                           if
                             List.length
                               (List.concat_map
                                  (fun v__r2 ->
                                    if
                                      (match v__r2 with _, _, _, _, f, _, _ -> f)
                                      = match v__r with _, _, _, _, f, _, _ -> f
                                    then v__r2 :: []
                                    else [])
                                  v__new)
                             = 1
                           then v__acc
                           else false)
                         true (List.rev v__new))
                      && (let v__new =
                            List.concat_map
                              (fun v_e ->
                                if
                                  not
                                    ((Rt.cmp_option String.compare)
                                       (match v_e with _, _, f, _, _, _, _ -> f)
                                       (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     = 0
                                    && (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0)
                                then v_e :: []
                                else [])
                              !s_entities
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                List.length
                                  (List.concat_map
                                     (fun v__r2 ->
                                       if
                                         ((match v__r2 with _, _, _, f, _, _, _ -> f)
                                         = match v__r with _, _, _, f, _, _, _ -> f)
                                         && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                                            = match v__r with _, _, _, _, _, f, _ -> f)
                                         && (match v__r2 with _, _, _, _, _, _, f -> f)
                                            = match v__r with _, _, _, _, _, _, f -> f
                                       then v__r2 :: []
                                       else [])
                                     v__new)
                                = 1
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && (let v__new =
                            List.concat_map
                              (fun v_e ->
                                if
                                  not
                                    ((Rt.cmp_option String.compare)
                                       (match v_e with _, _, f, _, _, _, _ -> f)
                                       (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     = 0
                                    && (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0)
                                then v_e :: []
                                else [])
                              !s_entities
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                match match v__r with _, f, _, _, _, _, _ -> f with
                                | None -> true
                                | Some v__k ->
                                    not
                                      ((M2.compare Int.compare)
                                         (M2.fold
                                            (fun v__c n acc ->
                                              M2.union
                                                (fun _ a b -> Some (a + b))
                                                acc
                                                (M2.map
                                                   (fun k -> k * n)
                                                   (if (match v__c with _, f -> f) = v__k then
                                                      M2.update v__c Rt.incr M2.empty
                                                    else M2.empty)))
                                            (List.fold_left
                                               (fun b v -> M2.update v Rt.incr b)
                                               M2.empty !s_config_entries)
                                            M2.empty)
                                         M2.empty
                                      = 0)
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && (let v__new =
                            List.concat_map
                              (fun v_e ->
                                if
                                  not
                                    ((Rt.cmp_option String.compare)
                                       (match v_e with _, _, f, _, _, _, _ -> f)
                                       (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     = 0
                                    && (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0)
                                then v_e :: []
                                else [])
                              !s_entities
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                match match v__r with _, _, f, _, _, _, _ -> f with
                                | None -> true
                                | Some v__k ->
                                    not
                                      ((M1.compare Int.compare)
                                         (M1.fold
                                            (fun v__c n acc ->
                                              M1.union
                                                (fun _ a b -> Some (a + b))
                                                acc
                                                (M1.map
                                                   (fun k -> k * n)
                                                   (if (match v__c with _, f -> f) = v__k then
                                                      M1.update v__c Rt.incr M1.empty
                                                    else M1.empty)))
                                            (List.fold_left
                                               (fun b v -> M1.update v Rt.incr b)
                                               M1.empty !s_devices)
                                            M1.empty)
                                         M1.empty
                                      = 0)
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && true
                    then begin
                      s_entities :=
                        List.concat_map
                          (fun v_e ->
                            if
                              not
                                ((Rt.cmp_option String.compare)
                                   (match v_e with _, _, f, _, _, _, _ -> f)
                                   (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                 = 0
                                && (Rt.cmp_option String.compare)
                                     (match v_e with _, f, _, _, _, _, _ -> f)
                                     (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                   = 0)
                            then v_e :: []
                            else [])
                          !s_entities
                    end
                    else begin
                      ()
                    end;
                    if
                      (let v__new =
                         List.concat_map
                           (fun v_e ->
                             (if
                                (Rt.cmp_option String.compare)
                                  (match v_e with _, _, f, _, _, _, _ -> f)
                                  (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                = 0
                              then
                                ( (match v_e with f, _, _, _, _, _, _ -> f),
                                  (match v_e with _, f, _, _, _, _, _ -> f),
                                  None,
                                  (match v_e with _, _, _, f, _, _, _ -> f),
                                  (match v_e with _, _, _, _, f, _, _ -> f),
                                  (match v_e with _, _, _, _, _, f, _ -> f),
                                  match v_e with _, _, _, _, _, _, f -> f )
                              else v_e)
                             :: [])
                           !s_entities
                       in
                       List.fold_left
                         (fun v__acc v__r ->
                           if
                             List.length
                               (List.concat_map
                                  (fun v__r2 ->
                                    if
                                      (match v__r2 with _, _, _, _, f, _, _ -> f)
                                      = match v__r with _, _, _, _, f, _, _ -> f
                                    then v__r2 :: []
                                    else [])
                                  v__new)
                             = 1
                           then v__acc
                           else false)
                         true (List.rev v__new))
                      && (let v__new =
                            List.concat_map
                              (fun v_e ->
                                (if
                                   (Rt.cmp_option String.compare)
                                     (match v_e with _, _, f, _, _, _, _ -> f)
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                   = 0
                                 then
                                   ( (match v_e with f, _, _, _, _, _, _ -> f),
                                     (match v_e with _, f, _, _, _, _, _ -> f),
                                     None,
                                     (match v_e with _, _, _, f, _, _, _ -> f),
                                     (match v_e with _, _, _, _, f, _, _ -> f),
                                     (match v_e with _, _, _, _, _, f, _ -> f),
                                     match v_e with _, _, _, _, _, _, f -> f )
                                 else v_e)
                                :: [])
                              !s_entities
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                List.length
                                  (List.concat_map
                                     (fun v__r2 ->
                                       if
                                         ((match v__r2 with _, _, _, f, _, _, _ -> f)
                                         = match v__r with _, _, _, f, _, _, _ -> f)
                                         && ((match v__r2 with _, _, _, _, _, f, _ -> f)
                                            = match v__r with _, _, _, _, _, f, _ -> f)
                                         && (match v__r2 with _, _, _, _, _, _, f -> f)
                                            = match v__r with _, _, _, _, _, _, f -> f
                                       then v__r2 :: []
                                       else [])
                                     v__new)
                                = 1
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && (let v__new =
                            List.concat_map
                              (fun v_e ->
                                (if
                                   (Rt.cmp_option String.compare)
                                     (match v_e with _, _, f, _, _, _, _ -> f)
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                   = 0
                                 then
                                   ( (match v_e with f, _, _, _, _, _, _ -> f),
                                     (match v_e with _, f, _, _, _, _, _ -> f),
                                     None,
                                     (match v_e with _, _, _, f, _, _, _ -> f),
                                     (match v_e with _, _, _, _, f, _, _ -> f),
                                     (match v_e with _, _, _, _, _, f, _ -> f),
                                     match v_e with _, _, _, _, _, _, f -> f )
                                 else v_e)
                                :: [])
                              !s_entities
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                match match v__r with _, f, _, _, _, _, _ -> f with
                                | None -> true
                                | Some v__k ->
                                    not
                                      ((M2.compare Int.compare)
                                         (M2.fold
                                            (fun v__c n acc ->
                                              M2.union
                                                (fun _ a b -> Some (a + b))
                                                acc
                                                (M2.map
                                                   (fun k -> k * n)
                                                   (if (match v__c with _, f -> f) = v__k then
                                                      M2.update v__c Rt.incr M2.empty
                                                    else M2.empty)))
                                            (List.fold_left
                                               (fun b v -> M2.update v Rt.incr b)
                                               M2.empty !s_config_entries)
                                            M2.empty)
                                         M2.empty
                                      = 0)
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && (let v__new =
                            List.concat_map
                              (fun v_e ->
                                (if
                                   (Rt.cmp_option String.compare)
                                     (match v_e with _, _, f, _, _, _, _ -> f)
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                   = 0
                                 then
                                   ( (match v_e with f, _, _, _, _, _, _ -> f),
                                     (match v_e with _, f, _, _, _, _, _ -> f),
                                     None,
                                     (match v_e with _, _, _, f, _, _, _ -> f),
                                     (match v_e with _, _, _, _, f, _, _ -> f),
                                     (match v_e with _, _, _, _, _, f, _ -> f),
                                     match v_e with _, _, _, _, _, _, f -> f )
                                 else v_e)
                                :: [])
                              !s_entities
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                match match v__r with _, _, f, _, _, _, _ -> f with
                                | None -> true
                                | Some v__k ->
                                    not
                                      ((M1.compare Int.compare)
                                         (M1.fold
                                            (fun v__c n acc ->
                                              M1.union
                                                (fun _ a b -> Some (a + b))
                                                acc
                                                (M1.map
                                                   (fun k -> k * n)
                                                   (if (match v__c with _, f -> f) = v__k then
                                                      M1.update v__c Rt.incr M1.empty
                                                    else M1.empty)))
                                            (List.fold_left
                                               (fun b v -> M1.update v Rt.incr b)
                                               M1.empty !s_devices)
                                            M1.empty)
                                         M1.empty
                                      = 0)
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && true
                    then begin
                      s_entities :=
                        List.concat_map
                          (fun v_e ->
                            (if
                               (Rt.cmp_option String.compare)
                                 (match v_e with _, _, f, _, _, _, _ -> f)
                                 (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                               = 0
                             then
                               ( (match v_e with f, _, _, _, _, _, _ -> f),
                                 (match v_e with _, f, _, _, _, _, _ -> f),
                                 None,
                                 (match v_e with _, _, _, f, _, _, _ -> f),
                                 (match v_e with _, _, _, _, f, _, _ -> f),
                                 (match v_e with _, _, _, _, _, f, _ -> f),
                                 match v_e with _, _, _, _, _, _, f -> f )
                             else v_e)
                            :: [])
                          !s_entities
                    end
                    else begin
                      ()
                    end;
                    if
                      (let v__new =
                         List.concat_map
                           (fun v_d ->
                             if
                               not
                                 ((match v_d with _, f -> f)
                                 = match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                             then v_d :: []
                             else [])
                           !s_devices
                       in
                       List.fold_left
                         (fun v__acc v__r ->
                           if
                             match match v__r with _, _, f, _, _, _, _ -> f with
                             | None -> true
                             | Some v__k ->
                                 not
                                   ((M1.compare Int.compare)
                                      (M1.fold
                                         (fun v__c n acc ->
                                           M1.union
                                             (fun _ a b -> Some (a + b))
                                             acc
                                             (M1.map
                                                (fun k -> k * n)
                                                (if (match v__c with _, f -> f) = v__k then
                                                   M1.update v__c Rt.incr M1.empty
                                                 else M1.empty)))
                                         (List.fold_left (fun b v -> M1.update v Rt.incr b) M1.empty v__new)
                                         M1.empty)
                                      M1.empty
                                   = 0)
                           then v__acc
                           else false)
                         true (List.rev !s_entities))
                      && (let v__new =
                            List.concat_map
                              (fun v_d ->
                                if
                                  not
                                    ((match v_d with _, f -> f)
                                    = match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                                then v_d :: []
                                else [])
                              !s_devices
                          in
                          List.fold_left
                            (fun v__acc v__r ->
                              if
                                List.length
                                  (List.concat_map
                                     (fun v__r2 ->
                                       if (match v__r2 with _, f -> f) = match v__r with _, f -> f then
                                         v__r2 :: []
                                       else [])
                                     v__new)
                                = 1
                              then v__acc
                              else false)
                            true (List.rev v__new))
                      && true
                    then begin
                      s_devices :=
                        List.concat_map
                          (fun v_d ->
                            if
                              not
                                ((match v_d with _, f -> f)
                                = match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                            then v_d :: []
                            else [])
                          !s_devices
                    end
                    else begin
                      ()
                    end
                  end
                  else
                    begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_entity_id" then begin
                      emit
                        ( None,
                          None,
                          S0.empty,
                          List.fold_left
                            (fun v_found v_e -> Some v_e)
                            None
                            (List.rev
                               (List.concat_map
                                  (fun v_e ->
                                    if
                                      (match v_e with _, _, _, _, f, _, _ -> f)
                                      = match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f
                                    then v_e :: []
                                    else [])
                                  !s_entities)) )
                    end
                    else
                      begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_triple" then begin
                        emit
                          ( None,
                            List.fold_left
                              (fun v_found v_e -> Some (match v_e with _, _, _, _, f, _, _ -> f))
                              None
                              (List.rev
                                 (List.concat_map
                                    (fun v_e ->
                                      if
                                        ((match v_e with _, _, _, f, _, _, _ -> f)
                                        = match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f)
                                        && ((match v_e with _, _, _, _, _, f, _ -> f)
                                           = match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f)
                                        && (match v_e with _, _, _, _, _, _, f -> f)
                                           = match v_q with _, _, _, _, _, _, _, _, _, _, f -> f
                                      then v_e :: []
                                      else [])
                                    !s_entities)),
                            S0.empty,
                            None )
                      end
                      else
                        begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_config_entry"
                        then begin
                          emit
                            ( None,
                              None,
                              S0.of_list
                                (List.concat_map
                                   (fun v_e ->
                                     if
                                       (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0
                                     then (match v_e with _, _, _, _, f, _, _ -> f) :: []
                                     else [])
                                   !s_entities),
                              None )
                        end
                        else
                          begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_device" then begin
                            emit
                              ( None,
                                None,
                                S0.of_list
                                  (List.concat_map
                                     (fun v_e ->
                                       if
                                         (Rt.cmp_option String.compare)
                                           (match v_e with _, _, f, _, _, _, _ -> f)
                                           (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f)
                                         = 0
                                       then (match v_e with _, _, _, _, f, _, _ -> f) :: []
                                       else [])
                                     !s_entities),
                                None )
                          end
                          else
                            begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_area" then begin
                              emit
                                ( None,
                                  None,
                                  S0.of_list
                                    (List.concat_map
                                       (fun v_e ->
                                         if
                                           (Rt.cmp_option String.compare)
                                             (match v_e with f, _, _, _, _, _, _ -> f)
                                             (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                           = 0
                                         then (match v_e with _, _, _, _, f, _, _ -> f) :: []
                                         else [])
                                       !s_entities),
                                  None )
                            end
                            else
                              begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "target_area"
                              then begin
                                emit
                                  ( None,
                                    None,
                                    S0.union
                                      (S0.of_list
                                         (List.concat_map
                                            (fun v_e ->
                                              if
                                                (Rt.cmp_option String.compare)
                                                  (match v_e with f, _, _, _, _, _, _ -> f)
                                                  (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                                = 0
                                              then (match v_e with _, _, _, _, f, _, _ -> f) :: []
                                              else [])
                                            !s_entities))
                                      (S0.of_list
                                         (List.concat_map
                                            (fun v_d ->
                                              List.concat_map
                                                (fun v_e ->
                                                  if
                                                    (Rt.cmp_option String.compare)
                                                      (match v_d with f, _ -> f)
                                                      (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                                    = 0
                                                  then
                                                    if
                                                      (Rt.cmp_option String.compare)
                                                        (match v_e with _, _, f, _, _, _, _ -> f)
                                                        (Some (match v_d with _, f -> f))
                                                      = 0
                                                    then
                                                      if
                                                        (Rt.cmp_option String.compare)
                                                          (match v_e with f, _, _, _, _, _, _ -> f)
                                                          None
                                                        = 0
                                                      then (match v_e with _, _, _, _, f, _, _ -> f) :: []
                                                      else []
                                                    else []
                                                  else [])
                                                !s_entities)
                                            !s_devices)),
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
                  end
                end
              end
            end
          end
        end
      end
    end
