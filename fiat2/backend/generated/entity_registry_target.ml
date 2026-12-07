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

module K2 = struct
  type t = string option

  let compare = Rt.cmp_option String.compare
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

module K3 = struct
  type t = string option * string option * string option * string * string * string * string

  let compare =
   fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
    match (Rt.cmp_option String.compare) a0 b0 with
    | 0 -> (
        match (Rt.cmp_option String.compare) a1 b1 with
        | 0 -> (
            match (Rt.cmp_option String.compare) a2 b2 with
            | 0 -> (
                match String.compare a3 b3 with
                | 0 -> (
                    match String.compare a4 b4 with
                    | 0 -> ( match String.compare a5 b5 with 0 -> String.compare a6 b6 | c -> c)
                    | c -> c)
                | c -> c)
            | c -> c)
        | c -> c)
    | c -> c
end

module M3 = Map.Make (K3)
module S3 = Set.Make (K3)

module K4 = struct
  type t = string option * string

  let compare =
   fun (a0, a1) (b0, b1) ->
    match (Rt.cmp_option String.compare) a0 b0 with 0 -> String.compare a1 b1 | c -> c
end

module M4 = Map.Make (K4)
module S4 = Set.Make (K4)

module K5 = struct
  type t = string * string

  let compare = fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> String.compare a1 b1 | c -> c
end

module M5 = Map.Make (K5)
module S5 = Set.Make (K5)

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
  let s_config_entries =
    ref
      (List.fold_left
         (fun v__acc v__tup -> M0.add (match v__tup with _, f -> f) v__tup v__acc)
         M0.empty (List.rev []))
  in
  let s_devices =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with _, f -> f) v__tup v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M2.add
              (match v__tup with f, _ -> f)
              (M4.update v__tup Rt.incr
                 (match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                 | None -> M4.empty
                 | Some v__b -> v__b))
              v__acc)
          M2.empty (List.rev []) )
  in
  let s_entities =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with _, _, _, _, f, _, _ -> f) v__tup v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.add
              ( (match v__tup with _, _, _, f, _, _, _ -> f),
                (match v__tup with _, _, _, _, _, f, _ -> f),
                match v__tup with _, _, _, _, _, _, f -> f )
              v__tup v__acc)
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M2.add
              (match v__tup with _, f, _, _, _, _, _ -> f)
              (M3.update v__tup Rt.incr
                 (match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                 | None -> M3.empty
                 | Some v__b -> v__b))
              v__acc)
          M2.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M2.add
              (match v__tup with _, _, f, _, _, _, _ -> f)
              (M3.update v__tup Rt.incr
                 (match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                 | None -> M3.empty
                 | Some v__b -> v__b))
              v__acc)
          M2.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M2.add
              (match v__tup with f, _, _, _, _, _, _ -> f)
              (M3.update v__tup Rt.incr
                 (match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                 | None -> M3.empty
                 | Some v__b -> v__b))
              v__acc)
          M2.empty (List.rev []) )
  in
  (s_config_entries, s_devices, s_entities)

let step (s_config_entries, s_devices, s_entities) (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "add_config_entry" then
    begin if
      let v__pk_row =
        ( (match v_q with _, _, _, _, _, _, f, _, _, _, _ -> f),
          match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f )
      in
      (M5.compare Int.compare)
        (match M0.find_opt (match v__pk_row with _, f -> f) !s_config_entries with
        | None -> M5.empty
        | Some v__r -> M5.update v__r Rt.incr M5.empty)
        M5.empty
      = 0
    then begin
      s_config_entries :=
        let v__acc = !s_config_entries in
        let v__tup =
          ( (match v_q with _, _, _, _, _, _, f, _, _, _, _ -> f),
            match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f )
        in
        M0.add (match v__tup with _, f -> f) v__tup v__acc
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "remove_config_entry" then begin
      s_entities :=
        ( List.fold_left
            (fun v__acc v__tup -> M0.remove (match v__tup with _, _, _, _, f, _, _ -> f) v__acc)
            (match !s_entities with f, _, _, _, _ -> f)
            (List.rev
               (List.stable_sort
                  (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                    match (Rt.cmp_option String.compare) a0 b0 with
                    | 0 -> (
                        match (Rt.cmp_option String.compare) a1 b1 with
                        | 0 -> (
                            match (Rt.cmp_option String.compare) a2 b2 with
                            | 0 -> (
                                match String.compare a3 b3 with
                                | 0 -> (
                                    match String.compare a4 b4 with
                                    | 0 -> (
                                        match String.compare a5 b5 with 0 -> String.compare a6 b6 | c -> c)
                                    | c -> c)
                                | c -> c)
                            | c -> c)
                        | c -> c)
                    | c -> c)
                  (match
                     M2.find_opt
                       (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                       (match !s_entities with _, _, f, _, _ -> f)
                   with
                  | None -> []
                  | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
          List.fold_left
            (fun v__acc v__tup ->
              M1.remove
                ( (match v__tup with _, _, _, f, _, _, _ -> f),
                  (match v__tup with _, _, _, _, _, f, _ -> f),
                  match v__tup with _, _, _, _, _, _, f -> f )
                v__acc)
            (match !s_entities with _, f, _, _, _ -> f)
            (List.rev
               (List.stable_sort
                  (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                    match (Rt.cmp_option String.compare) a0 b0 with
                    | 0 -> (
                        match (Rt.cmp_option String.compare) a1 b1 with
                        | 0 -> (
                            match (Rt.cmp_option String.compare) a2 b2 with
                            | 0 -> (
                                match String.compare a3 b3 with
                                | 0 -> (
                                    match String.compare a4 b4 with
                                    | 0 -> (
                                        match String.compare a5 b5 with 0 -> String.compare a6 b6 | c -> c)
                                    | c -> c)
                                | c -> c)
                            | c -> c)
                        | c -> c)
                    | c -> c)
                  (match
                     M2.find_opt
                       (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                       (match !s_entities with _, _, f, _, _ -> f)
                   with
                  | None -> []
                  | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
          M2.remove
            (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
            (match !s_entities with _, _, f, _, _ -> f),
          List.fold_left
            (fun v__acc v__tup ->
              match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
              | None -> v__acc
              | Some v__b ->
                  let v__b =
                    M3.fold (fun v k b -> M3.update v (Rt.decr k) b) (M3.update v__tup Rt.incr M3.empty) v__b
                  in
                  if (M3.compare Int.compare) v__b M3.empty = 0 then
                    M2.remove (match v__tup with _, _, f, _, _, _, _ -> f) v__acc
                  else M2.add (match v__tup with _, _, f, _, _, _, _ -> f) v__b v__acc)
            (match !s_entities with _, _, _, f, _ -> f)
            (List.rev
               (List.stable_sort
                  (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                    match (Rt.cmp_option String.compare) a0 b0 with
                    | 0 -> (
                        match (Rt.cmp_option String.compare) a1 b1 with
                        | 0 -> (
                            match (Rt.cmp_option String.compare) a2 b2 with
                            | 0 -> (
                                match String.compare a3 b3 with
                                | 0 -> (
                                    match String.compare a4 b4 with
                                    | 0 -> (
                                        match String.compare a5 b5 with 0 -> String.compare a6 b6 | c -> c)
                                    | c -> c)
                                | c -> c)
                            | c -> c)
                        | c -> c)
                    | c -> c)
                  (match
                     M2.find_opt
                       (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                       (match !s_entities with _, _, f, _, _ -> f)
                   with
                  | None -> []
                  | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
          List.fold_left
            (fun v__acc v__tup ->
              match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
              | None -> v__acc
              | Some v__b ->
                  let v__b =
                    M3.fold (fun v k b -> M3.update v (Rt.decr k) b) (M3.update v__tup Rt.incr M3.empty) v__b
                  in
                  if (M3.compare Int.compare) v__b M3.empty = 0 then
                    M2.remove (match v__tup with f, _, _, _, _, _, _ -> f) v__acc
                  else M2.add (match v__tup with f, _, _, _, _, _, _ -> f) v__b v__acc)
            (match !s_entities with _, _, _, _, f -> f)
            (List.rev
               (List.stable_sort
                  (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                    match (Rt.cmp_option String.compare) a0 b0 with
                    | 0 -> (
                        match (Rt.cmp_option String.compare) a1 b1 with
                        | 0 -> (
                            match (Rt.cmp_option String.compare) a2 b2 with
                            | 0 -> (
                                match String.compare a3 b3 with
                                | 0 -> (
                                    match String.compare a4 b4 with
                                    | 0 -> (
                                        match String.compare a5 b5 with 0 -> String.compare a6 b6 | c -> c)
                                    | c -> c)
                                | c -> c)
                            | c -> c)
                        | c -> c)
                    | c -> c)
                  (match
                     M2.find_opt
                       (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
                       (match !s_entities with _, _, f, _, _ -> f)
                   with
                  | None -> []
                  | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))) );
      if
        (M3.compare Int.compare)
          (match
             M2.find_opt
               (Some (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f))
               (match !s_entities with _, _, f, _, _ -> f)
           with
          | None -> M3.empty
          | Some v__b -> v__b)
          M3.empty
        = 0
      then begin
        s_config_entries :=
          M0.remove (match v_q with _, _, _, _, _, _, _, f, _, _, _ -> f) !s_config_entries
      end
      else begin
        ()
      end
    end
    else
      begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "add_device" then
        begin if
          let v__pk_row =
            ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
              match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f )
          in
          (M4.compare Int.compare)
            (match M0.find_opt (match v__pk_row with _, f -> f) (match !s_devices with f, _ -> f) with
            | None -> M4.empty
            | Some v__r -> M4.update v__r Rt.incr M4.empty)
            M4.empty
          = 0
        then begin
          s_devices :=
            ( (let v__acc = match !s_devices with f, _ -> f in
               let v__tup =
                 ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                   match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f )
               in
               M0.add (match v__tup with _, f -> f) v__tup v__acc),
              let v__acc = match !s_devices with _, f -> f in
              let v__tup =
                ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                  match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f )
              in
              M2.add
                (match v__tup with f, _ -> f)
                (M4.update v__tup Rt.incr
                   (match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                   | None -> M4.empty
                   | Some v__b -> v__b))
                v__acc )
        end
        else begin
          ()
        end
        end
      else
        begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "move_device" then begin
          s_devices :=
            ( (match
                 M0.find_opt
                   (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                   (match !s_devices with f, _ -> f)
               with
              | None -> ( match !s_devices with f, _ -> f)
              | Some v__r ->
                  let v__acc = match !s_devices with f, _ -> f in
                  let v__tup =
                    let v_d = v__r in
                    ((match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f), match v_d with _, f -> f)
                  in
                  M0.add (match v__tup with _, f -> f) v__tup v__acc),
              match
                M0.find_opt
                  (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                  (match !s_devices with f, _ -> f)
              with
              | None -> ( match !s_devices with _, f -> f)
              | Some v__tup ->
                  let v__acc = match !s_devices with _, f -> f in
                  let v__acc =
                    match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                    | None -> v__acc
                    | Some v__b ->
                        let v__b =
                          M4.fold
                            (fun v k b -> M4.update v (Rt.decr k) b)
                            (M4.update v__tup Rt.incr M4.empty) v__b
                        in
                        if (M4.compare Int.compare) v__b M4.empty = 0 then
                          M2.remove (match v__tup with f, _ -> f) v__acc
                        else M2.add (match v__tup with f, _ -> f) v__b v__acc
                  in
                  let v__tup =
                    let v_d = v__tup in
                    ((match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f), match v_d with _, f -> f)
                  in
                  M2.add
                    (match v__tup with f, _ -> f)
                    (M4.update v__tup Rt.incr
                       (match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                       | None -> M4.empty
                       | Some v__b -> v__b))
                    v__acc )
        end
        else
          begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "create" then
            begin if
              (let v__pk_row =
                 ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                   (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                   (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                   match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
               in
               (M3.compare Int.compare)
                 (match
                    M0.find_opt
                      (match v__pk_row with _, _, _, _, f, _, _ -> f)
                      (match !s_entities with f, _, _, _, _ -> f)
                  with
                 | None -> M3.empty
                 | Some v__r -> M3.update v__r Rt.incr M3.empty)
                 M3.empty
               = 0)
              && (let v__pk_row =
                    ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                      match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                  in
                  (M3.compare Int.compare)
                    (match
                       M1.find_opt
                         ( (match v__pk_row with _, _, _, f, _, _, _ -> f),
                           (match v__pk_row with _, _, _, _, _, f, _ -> f),
                           match v__pk_row with _, _, _, _, _, _, f -> f )
                         (match !s_entities with _, f, _, _, _ -> f)
                     with
                    | None -> M3.empty
                    | Some v__r -> M3.update v__r Rt.incr M3.empty)
                    M3.empty
                  = 0)
              && (let v__r =
                    ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                      match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                  in
                  match match v__r with _, f, _, _, _, _, _ -> f with
                  | None -> true
                  | Some v__k ->
                      not
                        ((M5.compare Int.compare)
                           (match M0.find_opt v__k !s_config_entries with
                           | None -> M5.empty
                           | Some v__r -> M5.update v__r Rt.incr M5.empty)
                           M5.empty
                        = 0))
              &&
              let v__r =
                ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                  (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                  (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                  match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
              in
              match match v__r with _, _, f, _, _, _, _ -> f with
              | None -> true
              | Some v__k ->
                  not
                    ((M4.compare Int.compare)
                       (match M0.find_opt v__k (match !s_devices with f, _ -> f) with
                       | None -> M4.empty
                       | Some v__r -> M4.update v__r Rt.incr M4.empty)
                       M4.empty
                    = 0)
            then begin
              s_entities :=
                ( (let v__acc = match !s_entities with f, _, _, _, _ -> f in
                   let v__tup =
                     ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                       match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                   in
                   M0.add (match v__tup with _, _, _, _, f, _, _ -> f) v__tup v__acc),
                  (let v__acc = match !s_entities with _, f, _, _, _ -> f in
                   let v__tup =
                     ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                       match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                   in
                   M1.add
                     ( (match v__tup with _, _, _, f, _, _, _ -> f),
                       (match v__tup with _, _, _, _, _, f, _ -> f),
                       match v__tup with _, _, _, _, _, _, f -> f )
                     v__tup v__acc),
                  (let v__acc = match !s_entities with _, _, f, _, _ -> f in
                   let v__tup =
                     ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                       match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                   in
                   M2.add
                     (match v__tup with _, f, _, _, _, _, _ -> f)
                     (M3.update v__tup Rt.incr
                        (match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                        | None -> M3.empty
                        | Some v__b -> v__b))
                     v__acc),
                  (let v__acc = match !s_entities with _, _, _, f, _ -> f in
                   let v__tup =
                     ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                       (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                       match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                   in
                   M2.add
                     (match v__tup with _, _, f, _, _, _, _ -> f)
                     (M3.update v__tup Rt.incr
                        (match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                        | None -> M3.empty
                        | Some v__b -> v__b))
                     v__acc),
                  let v__acc = match !s_entities with _, _, _, _, f -> f in
                  let v__tup =
                    ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f),
                      (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                      match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                  in
                  M2.add
                    (match v__tup with f, _, _, _, _, _, _ -> f)
                    (M3.update v__tup Rt.incr
                       (match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                       | None -> M3.empty
                       | Some v__b -> v__b))
                    v__acc )
            end
            else begin
              emit
                (match
                   match
                     M1.find_opt
                       ( (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                         (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                         match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                       (match !s_entities with _, f, _, _, _ -> f)
                   with
                   | None -> None
                   | Some v_e -> Some (match v_e with _, _, _, _, f, _, _ -> f)
                 with
                | None ->
                    ( Some
                        (if
                           match
                             M0.find_opt
                               (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                               (match !s_entities with f, _, _, _, _ -> f)
                           with
                           | None -> false
                           | Some v__ -> true
                         then "Entity with this ID is already registered"
                         else if
                           match match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f with
                           | None -> false
                           | Some v__k ->
                               not
                                 (match M0.find_opt v__k !s_config_entries with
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
            begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "update" then begin
              s_entities :=
                ( (match
                     M0.find_opt
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                       (match !s_entities with f, _, _, _, _ -> f)
                   with
                  | None -> ( match !s_entities with f, _, _, _, _ -> f)
                  | Some v__r ->
                      let v__acc = match !s_entities with f, _, _, _, _ -> f in
                      let v__tup =
                        let v_e = v__r in
                        ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                          (match v_e with _, f, _, _, _, _, _ -> f),
                          (match v_e with _, _, f, _, _, _, _ -> f),
                          (match v_e with _, _, _, f, _, _, _ -> f),
                          (match v_e with _, _, _, _, f, _, _ -> f),
                          (match v_e with _, _, _, _, _, f, _ -> f),
                          match v_e with _, _, _, _, _, _, f -> f )
                      in
                      M0.add (match v__tup with _, _, _, _, f, _, _ -> f) v__tup v__acc),
                  (match
                     M0.find_opt
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                       (match !s_entities with f, _, _, _, _ -> f)
                   with
                  | None -> ( match !s_entities with _, f, _, _, _ -> f)
                  | Some v__r ->
                      let v__acc = match !s_entities with _, f, _, _, _ -> f in
                      let v__tup =
                        let v_e = v__r in
                        ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                          (match v_e with _, f, _, _, _, _, _ -> f),
                          (match v_e with _, _, f, _, _, _, _ -> f),
                          (match v_e with _, _, _, f, _, _, _ -> f),
                          (match v_e with _, _, _, _, f, _, _ -> f),
                          (match v_e with _, _, _, _, _, f, _ -> f),
                          match v_e with _, _, _, _, _, _, f -> f )
                      in
                      M1.add
                        ( (match v__tup with _, _, _, f, _, _, _ -> f),
                          (match v__tup with _, _, _, _, _, f, _ -> f),
                          match v__tup with _, _, _, _, _, _, f -> f )
                        v__tup v__acc),
                  (match
                     M0.find_opt
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                       (match !s_entities with f, _, _, _, _ -> f)
                   with
                  | None -> ( match !s_entities with _, _, f, _, _ -> f)
                  | Some v__tup ->
                      let v__acc = match !s_entities with _, _, f, _, _ -> f in
                      M2.add
                        (match v__tup with _, f, _, _, _, _, _ -> f)
                        (M3.update
                           (let v_e = v__tup in
                            ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                              (match v_e with _, f, _, _, _, _, _ -> f),
                              (match v_e with _, _, f, _, _, _, _ -> f),
                              (match v_e with _, _, _, f, _, _, _ -> f),
                              (match v_e with _, _, _, _, f, _, _ -> f),
                              (match v_e with _, _, _, _, _, f, _ -> f),
                              match v_e with _, _, _, _, _, _, f -> f ))
                           Rt.incr
                           (match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                           | None -> M3.empty
                           | Some v__b ->
                               M3.fold
                                 (fun v k b -> M3.update v (Rt.decr k) b)
                                 (M3.update v__tup Rt.incr M3.empty) v__b))
                        v__acc),
                  (match
                     M0.find_opt
                       (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                       (match !s_entities with f, _, _, _, _ -> f)
                   with
                  | None -> ( match !s_entities with _, _, _, f, _ -> f)
                  | Some v__tup ->
                      let v__acc = match !s_entities with _, _, _, f, _ -> f in
                      M2.add
                        (match v__tup with _, _, f, _, _, _, _ -> f)
                        (M3.update
                           (let v_e = v__tup in
                            ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                              (match v_e with _, f, _, _, _, _, _ -> f),
                              (match v_e with _, _, f, _, _, _, _ -> f),
                              (match v_e with _, _, _, f, _, _, _ -> f),
                              (match v_e with _, _, _, _, f, _, _ -> f),
                              (match v_e with _, _, _, _, _, f, _ -> f),
                              match v_e with _, _, _, _, _, _, f -> f ))
                           Rt.incr
                           (match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                           | None -> M3.empty
                           | Some v__b ->
                               M3.fold
                                 (fun v k b -> M3.update v (Rt.decr k) b)
                                 (M3.update v__tup Rt.incr M3.empty) v__b))
                        v__acc),
                  match
                    M0.find_opt
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                      (match !s_entities with f, _, _, _, _ -> f)
                  with
                  | None -> ( match !s_entities with _, _, _, _, f -> f)
                  | Some v__tup ->
                      let v__acc = match !s_entities with _, _, _, _, f -> f in
                      let v__acc =
                        match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                        | None -> v__acc
                        | Some v__b ->
                            let v__b =
                              M3.fold
                                (fun v k b -> M3.update v (Rt.decr k) b)
                                (M3.update v__tup Rt.incr M3.empty) v__b
                            in
                            if (M3.compare Int.compare) v__b M3.empty = 0 then
                              M2.remove (match v__tup with f, _, _, _, _, _, _ -> f) v__acc
                            else M2.add (match v__tup with f, _, _, _, _, _, _ -> f) v__b v__acc
                      in
                      let v__tup =
                        let v_e = v__tup in
                        ( (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f),
                          (match v_e with _, f, _, _, _, _, _ -> f),
                          (match v_e with _, _, f, _, _, _, _ -> f),
                          (match v_e with _, _, _, f, _, _, _ -> f),
                          (match v_e with _, _, _, _, f, _, _ -> f),
                          (match v_e with _, _, _, _, _, f, _ -> f),
                          match v_e with _, _, _, _, _, _, f -> f )
                      in
                      M2.add
                        (match v__tup with f, _, _, _, _, _, _ -> f)
                        (M3.update v__tup Rt.incr
                           (match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                           | None -> M3.empty
                           | Some v__b -> v__b))
                        v__acc )
            end
            else
              begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "remove" then begin
                s_entities :=
                  ( M0.remove
                      (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                      (match !s_entities with f, _, _, _, _ -> f),
                    (match
                       M0.find_opt
                         (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                         (match !s_entities with f, _, _, _, _ -> f)
                     with
                    | None -> ( match !s_entities with _, f, _, _, _ -> f)
                    | Some v__r ->
                        M1.remove
                          ( (match v__r with _, _, _, f, _, _, _ -> f),
                            (match v__r with _, _, _, _, _, f, _ -> f),
                            match v__r with _, _, _, _, _, _, f -> f )
                          (match !s_entities with _, f, _, _, _ -> f)),
                    (match
                       M0.find_opt
                         (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                         (match !s_entities with f, _, _, _, _ -> f)
                     with
                    | None -> ( match !s_entities with _, _, f, _, _ -> f)
                    | Some v__tup -> (
                        let v__acc = match !s_entities with _, _, f, _, _ -> f in
                        match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                        | None -> v__acc
                        | Some v__b ->
                            let v__b =
                              M3.fold
                                (fun v k b -> M3.update v (Rt.decr k) b)
                                (M3.update v__tup Rt.incr M3.empty) v__b
                            in
                            if (M3.compare Int.compare) v__b M3.empty = 0 then
                              M2.remove (match v__tup with _, f, _, _, _, _, _ -> f) v__acc
                            else M2.add (match v__tup with _, f, _, _, _, _, _ -> f) v__b v__acc)),
                    (match
                       M0.find_opt
                         (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                         (match !s_entities with f, _, _, _, _ -> f)
                     with
                    | None -> ( match !s_entities with _, _, _, f, _ -> f)
                    | Some v__tup -> (
                        let v__acc = match !s_entities with _, _, _, f, _ -> f in
                        match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                        | None -> v__acc
                        | Some v__b ->
                            let v__b =
                              M3.fold
                                (fun v k b -> M3.update v (Rt.decr k) b)
                                (M3.update v__tup Rt.incr M3.empty) v__b
                            in
                            if (M3.compare Int.compare) v__b M3.empty = 0 then
                              M2.remove (match v__tup with _, _, f, _, _, _, _ -> f) v__acc
                            else M2.add (match v__tup with _, _, f, _, _, _, _ -> f) v__b v__acc)),
                    match
                      M0.find_opt
                        (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                        (match !s_entities with f, _, _, _, _ -> f)
                    with
                    | None -> ( match !s_entities with _, _, _, _, f -> f)
                    | Some v__tup -> (
                        let v__acc = match !s_entities with _, _, _, _, f -> f in
                        match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                        | None -> v__acc
                        | Some v__b ->
                            let v__b =
                              M3.fold
                                (fun v k b -> M3.update v (Rt.decr k) b)
                                (M3.update v__tup Rt.incr M3.empty) v__b
                            in
                            if (M3.compare Int.compare) v__b M3.empty = 0 then
                              M2.remove (match v__tup with f, _, _, _, _, _, _ -> f) v__acc
                            else M2.add (match v__tup with f, _, _, _, _, _, _ -> f) v__b v__acc) )
              end
              else
                begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "area_removed" then begin
                  s_devices :=
                    ( List.fold_left
                        (fun v__acc v__tup ->
                          let v__tup =
                            let v_d = v__tup in
                            (None, match v_d with _, f -> f)
                          in
                          M0.add (match v__tup with _, f -> f) v__tup v__acc)
                        (match !s_devices with f, _ -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1) (b0, b1) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> String.compare a1 b1
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_devices with _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M4.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                      List.fold_left
                        (fun v__acc v__tup ->
                          let v__acc =
                            match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                            | None -> v__acc
                            | Some v__b ->
                                let v__b =
                                  M4.fold
                                    (fun v k b -> M4.update v (Rt.decr k) b)
                                    (M4.update v__tup Rt.incr M4.empty) v__b
                                in
                                if (M4.compare Int.compare) v__b M4.empty = 0 then
                                  M2.remove (match v__tup with f, _ -> f) v__acc
                                else M2.add (match v__tup with f, _ -> f) v__b v__acc
                          in
                          let v__tup =
                            let v_d = v__tup in
                            (None, match v_d with _, f -> f)
                          in
                          M2.add
                            (match v__tup with f, _ -> f)
                            (M4.update v__tup Rt.incr
                               (match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                               | None -> M4.empty
                               | Some v__b -> v__b))
                            v__acc)
                        (match !s_devices with _, f -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1) (b0, b1) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> String.compare a1 b1
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_devices with _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M4.fold (fun v n l -> Rt.repeat v n l) v__b []))) );
                  s_entities :=
                    ( List.fold_left
                        (fun v__acc v__tup ->
                          let v__tup =
                            let v_e = v__tup in
                            ( None,
                              (match v_e with _, f, _, _, _, _, _ -> f),
                              (match v_e with _, _, f, _, _, _, _ -> f),
                              (match v_e with _, _, _, f, _, _, _ -> f),
                              (match v_e with _, _, _, _, f, _, _ -> f),
                              (match v_e with _, _, _, _, _, f, _ -> f),
                              match v_e with _, _, _, _, _, _, f -> f )
                          in
                          M0.add (match v__tup with _, _, _, _, f, _, _ -> f) v__tup v__acc)
                        (match !s_entities with f, _, _, _, _ -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> (
                                    match (Rt.cmp_option String.compare) a1 b1 with
                                    | 0 -> (
                                        match (Rt.cmp_option String.compare) a2 b2 with
                                        | 0 -> (
                                            match String.compare a3 b3 with
                                            | 0 -> (
                                                match String.compare a4 b4 with
                                                | 0 -> (
                                                    match String.compare a5 b5 with
                                                    | 0 -> String.compare a6 b6
                                                    | c -> c)
                                                | c -> c)
                                            | c -> c)
                                        | c -> c)
                                    | c -> c)
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_entities with _, _, _, _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                      List.fold_left
                        (fun v__acc v__tup ->
                          let v__tup =
                            let v_e = v__tup in
                            ( None,
                              (match v_e with _, f, _, _, _, _, _ -> f),
                              (match v_e with _, _, f, _, _, _, _ -> f),
                              (match v_e with _, _, _, f, _, _, _ -> f),
                              (match v_e with _, _, _, _, f, _, _ -> f),
                              (match v_e with _, _, _, _, _, f, _ -> f),
                              match v_e with _, _, _, _, _, _, f -> f )
                          in
                          M1.add
                            ( (match v__tup with _, _, _, f, _, _, _ -> f),
                              (match v__tup with _, _, _, _, _, f, _ -> f),
                              match v__tup with _, _, _, _, _, _, f -> f )
                            v__tup v__acc)
                        (match !s_entities with _, f, _, _, _ -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> (
                                    match (Rt.cmp_option String.compare) a1 b1 with
                                    | 0 -> (
                                        match (Rt.cmp_option String.compare) a2 b2 with
                                        | 0 -> (
                                            match String.compare a3 b3 with
                                            | 0 -> (
                                                match String.compare a4 b4 with
                                                | 0 -> (
                                                    match String.compare a5 b5 with
                                                    | 0 -> String.compare a6 b6
                                                    | c -> c)
                                                | c -> c)
                                            | c -> c)
                                        | c -> c)
                                    | c -> c)
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_entities with _, _, _, _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                      List.fold_left
                        (fun v__acc v__tup ->
                          M2.add
                            (match v__tup with _, f, _, _, _, _, _ -> f)
                            (M3.update
                               (let v_e = v__tup in
                                ( None,
                                  (match v_e with _, f, _, _, _, _, _ -> f),
                                  (match v_e with _, _, f, _, _, _, _ -> f),
                                  (match v_e with _, _, _, f, _, _, _ -> f),
                                  (match v_e with _, _, _, _, f, _, _ -> f),
                                  (match v_e with _, _, _, _, _, f, _ -> f),
                                  match v_e with _, _, _, _, _, _, f -> f ))
                               Rt.incr
                               (match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                               | None -> M3.empty
                               | Some v__b ->
                                   M3.fold
                                     (fun v k b -> M3.update v (Rt.decr k) b)
                                     (M3.update v__tup Rt.incr M3.empty) v__b))
                            v__acc)
                        (match !s_entities with _, _, f, _, _ -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> (
                                    match (Rt.cmp_option String.compare) a1 b1 with
                                    | 0 -> (
                                        match (Rt.cmp_option String.compare) a2 b2 with
                                        | 0 -> (
                                            match String.compare a3 b3 with
                                            | 0 -> (
                                                match String.compare a4 b4 with
                                                | 0 -> (
                                                    match String.compare a5 b5 with
                                                    | 0 -> String.compare a6 b6
                                                    | c -> c)
                                                | c -> c)
                                            | c -> c)
                                        | c -> c)
                                    | c -> c)
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_entities with _, _, _, _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                      List.fold_left
                        (fun v__acc v__tup ->
                          M2.add
                            (match v__tup with _, _, f, _, _, _, _ -> f)
                            (M3.update
                               (let v_e = v__tup in
                                ( None,
                                  (match v_e with _, f, _, _, _, _, _ -> f),
                                  (match v_e with _, _, f, _, _, _, _ -> f),
                                  (match v_e with _, _, _, f, _, _, _ -> f),
                                  (match v_e with _, _, _, _, f, _, _ -> f),
                                  (match v_e with _, _, _, _, _, f, _ -> f),
                                  match v_e with _, _, _, _, _, _, f -> f ))
                               Rt.incr
                               (match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                               | None -> M3.empty
                               | Some v__b ->
                                   M3.fold
                                     (fun v k b -> M3.update v (Rt.decr k) b)
                                     (M3.update v__tup Rt.incr M3.empty) v__b))
                            v__acc)
                        (match !s_entities with _, _, _, f, _ -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> (
                                    match (Rt.cmp_option String.compare) a1 b1 with
                                    | 0 -> (
                                        match (Rt.cmp_option String.compare) a2 b2 with
                                        | 0 -> (
                                            match String.compare a3 b3 with
                                            | 0 -> (
                                                match String.compare a4 b4 with
                                                | 0 -> (
                                                    match String.compare a5 b5 with
                                                    | 0 -> String.compare a6 b6
                                                    | c -> c)
                                                | c -> c)
                                            | c -> c)
                                        | c -> c)
                                    | c -> c)
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_entities with _, _, _, _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                      List.fold_left
                        (fun v__acc v__tup ->
                          let v__acc =
                            match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                            | None -> v__acc
                            | Some v__b ->
                                let v__b =
                                  M3.fold
                                    (fun v k b -> M3.update v (Rt.decr k) b)
                                    (M3.update v__tup Rt.incr M3.empty) v__b
                                in
                                if (M3.compare Int.compare) v__b M3.empty = 0 then
                                  M2.remove (match v__tup with f, _, _, _, _, _, _ -> f) v__acc
                                else M2.add (match v__tup with f, _, _, _, _, _, _ -> f) v__b v__acc
                          in
                          let v__tup =
                            let v_e = v__tup in
                            ( None,
                              (match v_e with _, f, _, _, _, _, _ -> f),
                              (match v_e with _, _, f, _, _, _, _ -> f),
                              (match v_e with _, _, _, f, _, _, _ -> f),
                              (match v_e with _, _, _, _, f, _, _ -> f),
                              (match v_e with _, _, _, _, _, f, _ -> f),
                              match v_e with _, _, _, _, _, _, f -> f )
                          in
                          M2.add
                            (match v__tup with f, _, _, _, _, _, _ -> f)
                            (M3.update v__tup Rt.incr
                               (match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                               | None -> M3.empty
                               | Some v__b -> v__b))
                            v__acc)
                        (match !s_entities with _, _, _, _, f -> f)
                        (List.rev
                           (List.stable_sort
                              (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                match (Rt.cmp_option String.compare) a0 b0 with
                                | 0 -> (
                                    match (Rt.cmp_option String.compare) a1 b1 with
                                    | 0 -> (
                                        match (Rt.cmp_option String.compare) a2 b2 with
                                        | 0 -> (
                                            match String.compare a3 b3 with
                                            | 0 -> (
                                                match String.compare a4 b4 with
                                                | 0 -> (
                                                    match String.compare a5 b5 with
                                                    | 0 -> String.compare a6 b6
                                                    | c -> c)
                                                | c -> c)
                                            | c -> c)
                                        | c -> c)
                                    | c -> c)
                                | c -> c)
                              (match
                                 M2.find_opt
                                   (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                   (match !s_entities with _, _, _, _, f -> f)
                               with
                              | None -> []
                              | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))) )
                end
                else
                  begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "device_removed" then begin
                    s_entities :=
                      ( List.fold_left
                          (fun v__acc v__tup ->
                            M0.remove (match v__tup with _, _, _, _, f, _, _ -> f) v__acc)
                          (match !s_entities with f, _, _, _, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (List.concat_map
                                   (fun v_e ->
                                     if
                                       (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0
                                     then v_e :: []
                                     else [])
                                   (match
                                      M2.find_opt
                                        (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                        (match !s_entities with _, _, _, f, _ -> f)
                                    with
                                   | None -> []
                                   | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b [])))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            M1.remove
                              ( (match v__tup with _, _, _, f, _, _, _ -> f),
                                (match v__tup with _, _, _, _, _, f, _ -> f),
                                match v__tup with _, _, _, _, _, _, f -> f )
                              v__acc)
                          (match !s_entities with _, f, _, _, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (List.concat_map
                                   (fun v_e ->
                                     if
                                       (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0
                                     then v_e :: []
                                     else [])
                                   (match
                                      M2.find_opt
                                        (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                        (match !s_entities with _, _, _, f, _ -> f)
                                    with
                                   | None -> []
                                   | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b [])))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                            | None -> v__acc
                            | Some v__b ->
                                let v__b =
                                  M3.fold
                                    (fun v k b -> M3.update v (Rt.decr k) b)
                                    (M3.update v__tup Rt.incr M3.empty) v__b
                                in
                                if (M3.compare Int.compare) v__b M3.empty = 0 then
                                  M2.remove (match v__tup with _, f, _, _, _, _, _ -> f) v__acc
                                else M2.add (match v__tup with _, f, _, _, _, _, _ -> f) v__b v__acc)
                          (match !s_entities with _, _, f, _, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (List.concat_map
                                   (fun v_e ->
                                     if
                                       (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0
                                     then v_e :: []
                                     else [])
                                   (match
                                      M2.find_opt
                                        (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                        (match !s_entities with _, _, _, f, _ -> f)
                                    with
                                   | None -> []
                                   | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b [])))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                            | None -> v__acc
                            | Some v__b ->
                                let v__b =
                                  M3.fold
                                    (fun v k b -> M3.update v (Rt.decr k) b)
                                    (M3.update v__tup Rt.incr M3.empty) v__b
                                in
                                if (M3.compare Int.compare) v__b M3.empty = 0 then
                                  M2.remove (match v__tup with _, _, f, _, _, _, _ -> f) v__acc
                                else M2.add (match v__tup with _, _, f, _, _, _, _ -> f) v__b v__acc)
                          (match !s_entities with _, _, _, f, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (List.concat_map
                                   (fun v_e ->
                                     if
                                       (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0
                                     then v_e :: []
                                     else [])
                                   (match
                                      M2.find_opt
                                        (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                        (match !s_entities with _, _, _, f, _ -> f)
                                    with
                                   | None -> []
                                   | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b [])))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                            | None -> v__acc
                            | Some v__b ->
                                let v__b =
                                  M3.fold
                                    (fun v k b -> M3.update v (Rt.decr k) b)
                                    (M3.update v__tup Rt.incr M3.empty) v__b
                                in
                                if (M3.compare Int.compare) v__b M3.empty = 0 then
                                  M2.remove (match v__tup with f, _, _, _, _, _, _ -> f) v__acc
                                else M2.add (match v__tup with f, _, _, _, _, _, _ -> f) v__b v__acc)
                          (match !s_entities with _, _, _, _, f -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (List.concat_map
                                   (fun v_e ->
                                     if
                                       (Rt.cmp_option String.compare)
                                         (match v_e with _, f, _, _, _, _, _ -> f)
                                         (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                       = 0
                                     then v_e :: []
                                     else [])
                                   (match
                                      M2.find_opt
                                        (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                        (match !s_entities with _, _, _, f, _ -> f)
                                    with
                                   | None -> []
                                   | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b [])))) );
                    s_entities :=
                      ( List.fold_left
                          (fun v__acc v__tup ->
                            let v__tup =
                              let v_e = v__tup in
                              ( (match v_e with f, _, _, _, _, _, _ -> f),
                                (match v_e with _, f, _, _, _, _, _ -> f),
                                None,
                                (match v_e with _, _, _, f, _, _, _ -> f),
                                (match v_e with _, _, _, _, f, _, _ -> f),
                                (match v_e with _, _, _, _, _, f, _ -> f),
                                match v_e with _, _, _, _, _, _, f -> f )
                            in
                            M0.add (match v__tup with _, _, _, _, f, _, _ -> f) v__tup v__acc)
                          (match !s_entities with f, _, _, _, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (match
                                   M2.find_opt
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     (match !s_entities with _, _, _, f, _ -> f)
                                 with
                                | None -> []
                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            let v__tup =
                              let v_e = v__tup in
                              ( (match v_e with f, _, _, _, _, _, _ -> f),
                                (match v_e with _, f, _, _, _, _, _ -> f),
                                None,
                                (match v_e with _, _, _, f, _, _, _ -> f),
                                (match v_e with _, _, _, _, f, _, _ -> f),
                                (match v_e with _, _, _, _, _, f, _ -> f),
                                match v_e with _, _, _, _, _, _, f -> f )
                            in
                            M1.add
                              ( (match v__tup with _, _, _, f, _, _, _ -> f),
                                (match v__tup with _, _, _, _, _, f, _ -> f),
                                match v__tup with _, _, _, _, _, _, f -> f )
                              v__tup v__acc)
                          (match !s_entities with _, f, _, _, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (match
                                   M2.find_opt
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     (match !s_entities with _, _, _, f, _ -> f)
                                 with
                                | None -> []
                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            M2.add
                              (match v__tup with _, f, _, _, _, _, _ -> f)
                              (M3.update
                                 (let v_e = v__tup in
                                  ( (match v_e with f, _, _, _, _, _, _ -> f),
                                    (match v_e with _, f, _, _, _, _, _ -> f),
                                    None,
                                    (match v_e with _, _, _, f, _, _, _ -> f),
                                    (match v_e with _, _, _, _, f, _, _ -> f),
                                    (match v_e with _, _, _, _, _, f, _ -> f),
                                    match v_e with _, _, _, _, _, _, f -> f ))
                                 Rt.incr
                                 (match M2.find_opt (match v__tup with _, f, _, _, _, _, _ -> f) v__acc with
                                 | None -> M3.empty
                                 | Some v__b ->
                                     M3.fold
                                       (fun v k b -> M3.update v (Rt.decr k) b)
                                       (M3.update v__tup Rt.incr M3.empty) v__b))
                              v__acc)
                          (match !s_entities with _, _, f, _, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (match
                                   M2.find_opt
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     (match !s_entities with _, _, _, f, _ -> f)
                                 with
                                | None -> []
                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            let v__acc =
                              match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                              | None -> v__acc
                              | Some v__b ->
                                  let v__b =
                                    M3.fold
                                      (fun v k b -> M3.update v (Rt.decr k) b)
                                      (M3.update v__tup Rt.incr M3.empty) v__b
                                  in
                                  if (M3.compare Int.compare) v__b M3.empty = 0 then
                                    M2.remove (match v__tup with _, _, f, _, _, _, _ -> f) v__acc
                                  else M2.add (match v__tup with _, _, f, _, _, _, _ -> f) v__b v__acc
                            in
                            let v__tup =
                              let v_e = v__tup in
                              ( (match v_e with f, _, _, _, _, _, _ -> f),
                                (match v_e with _, f, _, _, _, _, _ -> f),
                                None,
                                (match v_e with _, _, _, f, _, _, _ -> f),
                                (match v_e with _, _, _, _, f, _, _ -> f),
                                (match v_e with _, _, _, _, _, f, _ -> f),
                                match v_e with _, _, _, _, _, _, f -> f )
                            in
                            M2.add
                              (match v__tup with _, _, f, _, _, _, _ -> f)
                              (M3.update v__tup Rt.incr
                                 (match M2.find_opt (match v__tup with _, _, f, _, _, _, _ -> f) v__acc with
                                 | None -> M3.empty
                                 | Some v__b -> v__b))
                              v__acc)
                          (match !s_entities with _, _, _, f, _ -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (match
                                   M2.find_opt
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     (match !s_entities with _, _, _, f, _ -> f)
                                 with
                                | None -> []
                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))),
                        List.fold_left
                          (fun v__acc v__tup ->
                            M2.add
                              (match v__tup with f, _, _, _, _, _, _ -> f)
                              (M3.update
                                 (let v_e = v__tup in
                                  ( (match v_e with f, _, _, _, _, _, _ -> f),
                                    (match v_e with _, f, _, _, _, _, _ -> f),
                                    None,
                                    (match v_e with _, _, _, f, _, _, _ -> f),
                                    (match v_e with _, _, _, _, f, _, _ -> f),
                                    (match v_e with _, _, _, _, _, f, _ -> f),
                                    match v_e with _, _, _, _, _, _, f -> f ))
                                 Rt.incr
                                 (match M2.find_opt (match v__tup with f, _, _, _, _, _, _ -> f) v__acc with
                                 | None -> M3.empty
                                 | Some v__b ->
                                     M3.fold
                                       (fun v k b -> M3.update v (Rt.decr k) b)
                                       (M3.update v__tup Rt.incr M3.empty) v__b))
                              v__acc)
                          (match !s_entities with _, _, _, _, f -> f)
                          (List.rev
                             (List.stable_sort
                                (fun (a0, a1, a2, a3, a4, a5, a6) (b0, b1, b2, b3, b4, b5, b6) ->
                                  match (Rt.cmp_option String.compare) a0 b0 with
                                  | 0 -> (
                                      match (Rt.cmp_option String.compare) a1 b1 with
                                      | 0 -> (
                                          match (Rt.cmp_option String.compare) a2 b2 with
                                          | 0 -> (
                                              match String.compare a3 b3 with
                                              | 0 -> (
                                                  match String.compare a4 b4 with
                                                  | 0 -> (
                                                      match String.compare a5 b5 with
                                                      | 0 -> String.compare a6 b6
                                                      | c -> c)
                                                  | c -> c)
                                              | c -> c)
                                          | c -> c)
                                      | c -> c)
                                  | c -> c)
                                (match
                                   M2.find_opt
                                     (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                                     (match !s_entities with _, _, _, f, _ -> f)
                                 with
                                | None -> []
                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))) );
                    if
                      (M3.compare Int.compare)
                        (match
                           M2.find_opt
                             (Some (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f))
                             (match !s_entities with _, _, _, f, _ -> f)
                         with
                        | None -> M3.empty
                        | Some v__b -> v__b)
                        M3.empty
                      = 0
                    then begin
                      s_devices :=
                        ( M0.remove
                            (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                            (match !s_devices with f, _ -> f),
                          match
                            M0.find_opt
                              (match v_q with _, _, f, _, _, _, _, _, _, _, _ -> f)
                              (match !s_devices with f, _ -> f)
                          with
                          | None -> ( match !s_devices with _, f -> f)
                          | Some v__tup -> (
                              let v__acc = match !s_devices with _, f -> f in
                              match M2.find_opt (match v__tup with f, _ -> f) v__acc with
                              | None -> v__acc
                              | Some v__b ->
                                  let v__b =
                                    M4.fold
                                      (fun v k b -> M4.update v (Rt.decr k) b)
                                      (M4.update v__tup Rt.incr M4.empty) v__b
                                  in
                                  if (M4.compare Int.compare) v__b M4.empty = 0 then
                                    M2.remove (match v__tup with f, _ -> f) v__acc
                                  else M2.add (match v__tup with f, _ -> f) v__b v__acc) )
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
                          M0.find_opt
                            (match v_q with _, _, _, _, _, f, _, _, _, _, _ -> f)
                            (match !s_entities with f, _, _, _, _ -> f) )
                    end
                    else
                      begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_triple" then begin
                        emit
                          ( None,
                            (match
                               M1.find_opt
                                 ( (match v_q with _, _, _, _, f, _, _, _, _, _, _ -> f),
                                   (match v_q with _, _, _, _, _, _, _, _, _, f, _ -> f),
                                   match v_q with _, _, _, _, _, _, _, _, _, _, f -> f )
                                 (match !s_entities with _, f, _, _, _ -> f)
                             with
                            | None -> None
                            | Some v_e -> Some (match v_e with _, _, _, _, f, _, _ -> f)),
                            S0.empty,
                            None )
                      end
                      else
                        begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_config_entry"
                        then begin
                          emit
                            ( None,
                              None,
                              List.fold_left
                                (fun acc v_e ->
                                  S0.union acc (S0.add (match v_e with _, _, _, _, f, _, _ -> f) S0.empty))
                                S0.empty
                                (match
                                   M2.find_opt
                                     (match v_q with _, f, _, _, _, _, _, _, _, _, _ -> f)
                                     (match !s_entities with _, _, f, _, _ -> f)
                                 with
                                | None -> []
                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []),
                              None )
                        end
                        else
                          begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_device" then begin
                            emit
                              ( None,
                                None,
                                List.fold_left
                                  (fun acc v_e ->
                                    S0.union acc (S0.add (match v_e with _, _, _, _, f, _, _ -> f) S0.empty))
                                  S0.empty
                                  (match
                                     M2.find_opt
                                       (match v_q with _, _, _, f, _, _, _, _, _, _, _ -> f)
                                       (match !s_entities with _, _, _, f, _ -> f)
                                   with
                                  | None -> []
                                  | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []),
                                None )
                          end
                          else
                            begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "by_area" then begin
                              emit
                                ( None,
                                  None,
                                  List.fold_left
                                    (fun acc v_e ->
                                      S0.union acc
                                        (S0.add (match v_e with _, _, _, _, f, _, _ -> f) S0.empty))
                                    S0.empty
                                    (match
                                       M2.find_opt
                                         (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                         (match !s_entities with _, _, _, _, f -> f)
                                     with
                                    | None -> []
                                    | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []),
                                  None )
                            end
                            else
                              begin if (match v_q with _, _, _, _, _, _, _, _, f, _, _ -> f) = "target_area"
                              then begin
                                emit
                                  ( None,
                                    None,
                                    S0.union
                                      (List.fold_left
                                         (fun acc v_e ->
                                           S0.union acc
                                             (S0.add (match v_e with _, _, _, _, f, _, _ -> f) S0.empty))
                                         S0.empty
                                         (match
                                            M2.find_opt
                                              (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                              (match !s_entities with _, _, _, _, f -> f)
                                          with
                                         | None -> []
                                         | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b []))
                                      (List.fold_left
                                         (fun acc v_d ->
                                           S0.union acc
                                             (List.fold_left
                                                (fun acc v_e ->
                                                  S0.union acc
                                                    (if
                                                       (Rt.cmp_option String.compare)
                                                         (match v_e with f, _, _, _, _, _, _ -> f)
                                                         None
                                                       = 0
                                                     then
                                                       S0.add
                                                         (match v_e with _, _, _, _, f, _, _ -> f)
                                                         S0.empty
                                                     else S0.empty))
                                                S0.empty
                                                (match
                                                   M2.find_opt
                                                     (Some (match v_d with _, f -> f))
                                                     (match !s_entities with _, _, _, f, _ -> f)
                                                 with
                                                | None -> []
                                                | Some v__b -> M3.fold (fun v n l -> Rt.repeat v n l) v__b [])))
                                         S0.empty
                                         (match
                                            M2.find_opt
                                              (match v_q with f, _, _, _, _, _, _, _, _, _, _ -> f)
                                              (match !s_devices with _, f -> f)
                                          with
                                         | None -> []
                                         | Some v__b -> M4.fold (fun v n l -> Rt.repeat v n l) v__b [])),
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
