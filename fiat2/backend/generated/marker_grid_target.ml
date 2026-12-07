module K0 = struct
  type t = int * int * int

  let compare =
   fun (a0, a1, a2) (b0, b1, b2) ->
    match Int.compare a0 b0 with
    | 0 -> ( match Int.compare a1 b1 with 0 -> Int.compare a2 b2 | c -> c)
    | c -> c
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
  type t = int * int

  let compare = fun (a0, a1) (b0, b1) -> match Int.compare a0 b0 with 0 -> Int.compare a1 b1 | c -> c
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

type query = int * string * int * int
type answer = int M0.t

let init () =
  let s_markers =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M1.add (match v__tup with f, _, _ -> f) v__tup v__acc)
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M2.add
              (Rt.div (match v__tup with _, f, _ -> f) 160, Rt.div (match v__tup with _, _, f -> f) 160)
              (M0.update v__tup Rt.incr
                 (match
                    M2.find_opt
                      ( Rt.div (match v__tup with _, f, _ -> f) 160,
                        Rt.div (match v__tup with _, _, f -> f) 160 )
                      v__acc
                  with
                 | None -> M0.empty
                 | Some v__b -> v__b))
              v__acc)
          M2.empty (List.rev []) )
  in
  s_markers

let step s_markers (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, f, _, _ -> f) = "add" then
    begin if
      let v__pk_row =
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, _, f, _ -> f),
          match v_q with _, _, _, f -> f )
      in
      (M0.compare Int.compare)
        (match M1.find_opt (match v__pk_row with f, _, _ -> f) (match !s_markers with f, _ -> f) with
        | None -> M0.empty
        | Some v__r -> M0.update v__r Rt.incr M0.empty)
        M0.empty
      = 0
    then begin
      s_markers :=
        ( (let v__acc = match !s_markers with f, _ -> f in
           let v__tup =
             ( (match v_q with f, _, _, _ -> f),
               (match v_q with _, _, f, _ -> f),
               match v_q with _, _, _, f -> f )
           in
           M1.add (match v__tup with f, _, _ -> f) v__tup v__acc),
          let v__acc = match !s_markers with _, f -> f in
          let v__tup =
            ( (match v_q with f, _, _, _ -> f),
              (match v_q with _, _, f, _ -> f),
              match v_q with _, _, _, f -> f )
          in
          M2.add
            (Rt.div (match v__tup with _, f, _ -> f) 160, Rt.div (match v__tup with _, _, f -> f) 160)
            (M0.update v__tup Rt.incr
               (match
                  M2.find_opt
                    ( Rt.div (match v__tup with _, f, _ -> f) 160,
                      Rt.div (match v__tup with _, _, f -> f) 160 )
                    v__acc
                with
               | None -> M0.empty
               | Some v__b -> v__b))
            v__acc )
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, f, _, _ -> f) = "remove" then begin
      s_markers :=
        ( M1.remove (match v_q with f, _, _, _ -> f) (match !s_markers with f, _ -> f),
          match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_markers with f, _ -> f) with
          | None -> ( match !s_markers with _, f -> f)
          | Some v__tup -> (
              let v__acc = match !s_markers with _, f -> f in
              match
                M2.find_opt
                  ( Rt.div (match v__tup with _, f, _ -> f) 160,
                    Rt.div (match v__tup with _, _, f -> f) 160 )
                  v__acc
              with
              | None -> v__acc
              | Some v__b ->
                  let v__b =
                    M0.fold (fun v k b -> M0.update v (Rt.decr k) b) (M0.update v__tup Rt.incr M0.empty) v__b
                  in
                  if (M0.compare Int.compare) v__b M0.empty = 0 then
                    M2.remove
                      ( Rt.div (match v__tup with _, f, _ -> f) 160,
                        Rt.div (match v__tup with _, _, f -> f) 160 )
                      v__acc
                  else
                    M2.add
                      ( Rt.div (match v__tup with _, f, _ -> f) 160,
                        Rt.div (match v__tup with _, _, f -> f) 160 )
                      v__b v__acc) )
    end
    else
      begin if (match v_q with _, f, _, _ -> f) = "move" then begin
        s_markers :=
          ( (match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_markers with f, _ -> f) with
            | None -> ( match !s_markers with f, _ -> f)
            | Some v__r ->
                let v__acc = match !s_markers with f, _ -> f in
                let v__tup =
                  let v_m = v__r in
                  ( (match v_m with f, _, _ -> f),
                    (match v_q with _, _, f, _ -> f),
                    match v_q with _, _, _, f -> f )
                in
                M1.add (match v__tup with f, _, _ -> f) v__tup v__acc),
            match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_markers with f, _ -> f) with
            | None -> ( match !s_markers with _, f -> f)
            | Some v__tup ->
                let v__acc = match !s_markers with _, f -> f in
                let v__acc =
                  match
                    M2.find_opt
                      ( Rt.div (match v__tup with _, f, _ -> f) 160,
                        Rt.div (match v__tup with _, _, f -> f) 160 )
                      v__acc
                  with
                  | None -> v__acc
                  | Some v__b ->
                      let v__b =
                        M0.fold
                          (fun v k b -> M0.update v (Rt.decr k) b)
                          (M0.update v__tup Rt.incr M0.empty) v__b
                      in
                      if (M0.compare Int.compare) v__b M0.empty = 0 then
                        M2.remove
                          ( Rt.div (match v__tup with _, f, _ -> f) 160,
                            Rt.div (match v__tup with _, _, f -> f) 160 )
                          v__acc
                      else
                        M2.add
                          ( Rt.div (match v__tup with _, f, _ -> f) 160,
                            Rt.div (match v__tup with _, _, f -> f) 160 )
                          v__b v__acc
                in
                let v__tup =
                  let v_m = v__tup in
                  ( (match v_m with f, _, _ -> f),
                    (match v_q with _, _, f, _ -> f),
                    match v_q with _, _, _, f -> f )
                in
                M2.add
                  ( Rt.div (match v__tup with _, f, _ -> f) 160,
                    Rt.div (match v__tup with _, _, f -> f) 160 )
                  (M0.update v__tup Rt.incr
                     (match
                        M2.find_opt
                          ( Rt.div (match v__tup with _, f, _ -> f) 160,
                            Rt.div (match v__tup with _, _, f -> f) 160 )
                          v__acc
                      with
                     | None -> M0.empty
                     | Some v__b -> v__b))
                  v__acc )
      end
      else
        begin if (match v_q with _, f, _, _ -> f) = "near" then begin
          let v_near =
            let v__gx = Rt.div ((match v_q with _, _, f, _ -> f) - 80) 160 in
            let v__gy = Rt.div ((match v_q with _, _, _, f -> f) - 80) 160 in
            M0.fold
              (fun v_m n acc ->
                M0.union
                  (fun _ a b -> Some (a + b))
                  acc
                  (M0.map
                     (fun k -> k * n)
                     (if
                        not
                          (80 * 80
                          < ((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                            * ((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                            + ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f)
                              * ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f))
                      then M0.update v_m Rt.incr M0.empty
                      else M0.empty)))
              (M2.fold
                 (fun v__c n acc ->
                   M0.union
                     (fun _ a b -> Some (a + b))
                     acc
                     (M0.map
                        (fun k -> k * n)
                        (match M2.find_opt v__c (match !s_markers with _, f -> f) with
                        | None -> M0.empty
                        | Some v__b -> v__b)))
                 (M2.update
                    (v__gx + 1, v__gy + 1)
                    Rt.incr
                    (M2.update
                       (v__gx, v__gy + 1)
                       Rt.incr
                       (M2.update (v__gx + 1, v__gy) Rt.incr (M2.update (v__gx, v__gy) Rt.incr M2.empty))))
                 M0.empty)
              M0.empty
          in
          let v_d =
            S1.min_elt_opt
              (M1.fold
                 (fun v _ s -> S1.add v s)
                 (M0.fold
                    (fun v_m n acc ->
                      M1.union
                        (fun _ a b -> Some (a + b))
                        acc
                        (M1.map
                           (fun k -> k * n)
                           (M1.update
                              (((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                               * ((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                              + ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f)
                                * ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f))
                              Rt.incr M1.empty)))
                    v_near M1.empty)
                 S1.empty)
          in
          emit
            (M0.fold
               (fun v_m n acc ->
                 M0.union
                   (fun _ a b -> Some (a + b))
                   acc
                   (M0.map
                      (fun k -> k * n)
                      (if
                         (Rt.cmp_option Int.compare)
                           (Some
                              (((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                               * ((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                              + ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f)
                                * ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f)))
                           v_d
                         = 0
                       then M0.update v_m Rt.incr M0.empty
                       else M0.empty)))
               v_near M0.empty)
        end
        else begin
          ()
        end
        end
      end
    end
