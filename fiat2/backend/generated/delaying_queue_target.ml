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
  type t = string * int

  let compare = fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> Int.compare a1 b1 | c -> c
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

type query = string * int * int * string
type answer = int option * (string * int) list

let init () =
  let s_waiting =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M0.add (match v__tup with f, _ -> f) v__tup v__acc)
          M0.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.update
              (match v__tup with _, f -> f)
              (fun v__old ->
                Some (M2.update v__tup Rt.incr (match v__old with None -> M2.empty | Some v__b -> v__b)))
              v__acc)
          M1.empty (List.rev []),
        Rt.extreme Int.compare 1 (List.concat_map (fun v__tup -> (match v__tup with _, f -> f) :: []) []) )
  in
  s_waiting

let step s_waiting (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "add_after" then
    begin if (match v_q with _, f, _, _ -> f) < 1 then begin
      emit
        ( (match !s_waiting with _, _, f -> f),
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
          :: [] )
    end
    else begin
      (s_waiting :=
         let v__found =
           M0.find_opt (match v_q with f, _, _, _ -> f) (match !s_waiting with f, _, _ -> f)
         in
         ( (match v__found with
           | None -> ( match !s_waiting with f, _, _ -> f)
           | Some v__r ->
               let v__acc = match !s_waiting with f, _, _ -> f in
               let v__tup =
                 let v_w = v__r in
                 ( (match v_w with f, _ -> f),
                   if
                     ((match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f)
                     < match v_w with _, f -> f
                   then (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f
                   else match v_w with _, f -> f )
               in
               M0.add (match v__tup with f, _ -> f) v__tup v__acc),
           (match v__found with
           | None -> ( match !s_waiting with _, f, _ -> f)
           | Some v__tup ->
               let v__acc = match !s_waiting with _, f, _ -> f in
               let v__acc =
                 M1.update
                   (match v__tup with _, f -> f)
                   (function
                     | None -> None
                     | Some v__b ->
                         let v__b = M2.update v__tup (Rt.decr 1) v__b in
                         if M2.is_empty v__b then None else Some v__b)
                   v__acc
               in
               let v__tup =
                 let v_w = v__tup in
                 ( (match v_w with f, _ -> f),
                   if
                     ((match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f)
                     < match v_w with _, f -> f
                   then (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f
                   else match v_w with _, f -> f )
               in
               M1.update
                 (match v__tup with _, f -> f)
                 (fun v__old ->
                   Some (M2.update v__tup Rt.incr (match v__old with None -> M2.empty | Some v__b -> v__b)))
                 v__acc),
           Option.map fst
             (M1.min_binding_opt
                (match v__found with
                | None -> ( match !s_waiting with _, f, _ -> f)
                | Some v__tup ->
                    let v__acc = match !s_waiting with _, f, _ -> f in
                    let v__acc =
                      M1.update
                        (match v__tup with _, f -> f)
                        (function
                          | None -> None
                          | Some v__b ->
                              let v__b = M2.update v__tup (Rt.decr 1) v__b in
                              if M2.is_empty v__b then None else Some v__b)
                        v__acc
                    in
                    let v__tup =
                      let v_w = v__tup in
                      ( (match v_w with f, _ -> f),
                        if
                          ((match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f)
                          < match v_w with _, f -> f
                        then (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f
                        else match v_w with _, f -> f )
                    in
                    M1.update
                      (match v__tup with _, f -> f)
                      (fun v__old ->
                        Some
                          (M2.update v__tup Rt.incr
                             (match v__old with None -> M2.empty | Some v__b -> v__b)))
                      v__acc)) ));
      if
        let v__pk_row =
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
        in
        M2.is_empty
          (match M0.find_opt (match v__pk_row with f, _ -> f) (match !s_waiting with f, _, _ -> f) with
          | None -> M2.empty
          | Some v__r -> M2.update v__r Rt.incr M2.empty)
      then begin
        s_waiting :=
          ( (let v__acc = match !s_waiting with f, _, _ -> f in
             let v__tup =
               ( (match v_q with f, _, _, _ -> f),
                 (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
             in
             M0.add (match v__tup with f, _ -> f) v__tup v__acc),
            (let v__acc = match !s_waiting with _, f, _ -> f in
             let v__tup =
               ( (match v_q with f, _, _, _ -> f),
                 (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
             in
             M1.update
               (match v__tup with _, f -> f)
               (fun v__old ->
                 Some (M2.update v__tup Rt.incr (match v__old with None -> M2.empty | Some v__b -> v__b)))
               v__acc),
            let v__new =
              match
                ( (match v_q with f, _, _, _ -> f),
                  (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
              with
              | _, f -> f
            in
            match match !s_waiting with _, _, f -> f with
            | None -> Some v__new
            | Some v__m -> if v__new < v__m then Some v__new else Some v__m )
      end
      else begin
        ()
      end
    end
    end
  else
    begin if (match v_q with _, _, _, f -> f) = "tick" then begin
      let v_ready =
        List.concat_map
          (fun v_p -> (match v_p with _, f -> f) :: [])
          (List.stable_sort
             (fun (a0, a1) (b0, b1) ->
               match Int.compare a0 b0 with
               | 0 ->
                   (fun (a0, a1) (b0, b1) ->
                     match String.compare a0 b0 with 0 -> Int.compare a1 b1 | c -> c)
                     a1 b1
               | c -> c)
             (List.concat_map
                (fun v_w -> ((match v_w with _, f -> f), v_w) :: [])
                (if
                   match match !s_waiting with _, _, f -> f with
                   | None -> false
                   | Some v__m -> v__m < (match v_q with _, _, f, _ -> f) + 1
                 then
                   List.concat_map
                     (fun v__b -> M2.fold (fun v n l -> Rt.repeat v n l) v__b [])
                     (M1.fold
                        (fun _ v l -> v :: l)
                        (Rt.dict_range M1.split M1.add
                           (match !s_waiting with _, f, _ -> f)
                           None
                           (Some ((match v_q with _, _, f, _ -> f) + 1)))
                        [])
                 else [])))
      in
      if
        match match !s_waiting with _, _, f -> f with
        | None -> false
        | Some v__m -> v__m < (match v_q with _, _, f, _ -> f) + 1
      then begin
        s_waiting :=
          ( List.fold_left
              (fun v__acc v__tup -> M0.remove (match v__tup with f, _ -> f) v__acc)
              (match !s_waiting with f, _, _ -> f)
              (List.rev
                 (List.stable_sort
                    (fun (a0, a1) (b0, b1) ->
                      match String.compare a0 b0 with 0 -> Int.compare a1 b1 | c -> c)
                    (if
                       match match !s_waiting with _, _, f -> f with
                       | None -> false
                       | Some v__m -> v__m < (match v_q with _, _, f, _ -> f) + 1
                     then
                       List.concat_map
                         (fun v__b -> M2.fold (fun v n l -> Rt.repeat v n l) v__b [])
                         (M1.fold
                            (fun _ v l -> v :: l)
                            (Rt.dict_range M1.split M1.add
                               (match !s_waiting with _, f, _ -> f)
                               None
                               (Some ((match v_q with _, _, f, _ -> f) + 1)))
                            [])
                     else []))),
            Rt.dict_range M1.split M1.add
              (match !s_waiting with _, f, _ -> f)
              (Some ((match v_q with _, _, f, _ -> f) + 1))
              None,
            Option.map fst
              (M1.min_binding_opt
                 (Rt.dict_range M1.split M1.add
                    (match !s_waiting with _, f, _ -> f)
                    (Some ((match v_q with _, _, f, _ -> f) + 1))
                    None)) )
      end
      else begin
        ()
      end;
      emit ((match !s_waiting with _, _, f -> f), v_ready)
    end
    else begin
      ()
    end
    end
