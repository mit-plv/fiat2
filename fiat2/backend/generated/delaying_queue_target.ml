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

module K3 = struct
  type t = int * (string * int)

  let compare =
   fun (a0, a1) (b0, b1) ->
    match Int.compare a0 b0 with
    | 0 -> (fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> Int.compare a1 b1 | c -> c) a1 b1
    | c -> c
end

module M3 = Map.Make (K3)
module S3 = Set.Make (K3)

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
            M1.add
              (match v__tup with _, f -> f)
              (M2.update v__tup Rt.incr
                 (match M1.find_opt (match v__tup with _, f -> f) v__acc with
                 | None -> M2.empty
                 | Some v__b -> v__b))
              v__acc)
          M1.empty (List.rev []) )
  in
  s_waiting

let step s_waiting (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "add_after" then
    begin if (match v_q with _, f, _, _ -> f) < 1 then begin
      emit
        ( Option.map fst (M1.min_binding_opt (match !s_waiting with _, f -> f)),
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
          :: [] )
    end
    else begin
      (s_waiting :=
         ( (match M0.find_opt (match v_q with f, _, _, _ -> f) (match !s_waiting with f, _ -> f) with
           | None -> ( match !s_waiting with f, _ -> f)
           | Some v__r ->
               let v__acc = match !s_waiting with f, _ -> f in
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
           match M0.find_opt (match v_q with f, _, _, _ -> f) (match !s_waiting with f, _ -> f) with
           | None -> ( match !s_waiting with _, f -> f)
           | Some v__tup ->
               let v__acc = match !s_waiting with _, f -> f in
               let v__acc =
                 match M1.find_opt (match v__tup with _, f -> f) v__acc with
                 | None -> v__acc
                 | Some v__b ->
                     let v__b =
                       M2.fold
                         (fun v k b -> M2.update v (Rt.decr k) b)
                         (M2.update v__tup Rt.incr M2.empty) v__b
                     in
                     if (M2.compare Int.compare) v__b M2.empty = 0 then
                       M1.remove (match v__tup with _, f -> f) v__acc
                     else M1.add (match v__tup with _, f -> f) v__b v__acc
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
               M1.add
                 (match v__tup with _, f -> f)
                 (M2.update v__tup Rt.incr
                    (match M1.find_opt (match v__tup with _, f -> f) v__acc with
                    | None -> M2.empty
                    | Some v__b -> v__b))
                 v__acc ));
      if
        let v__pk_row =
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
        in
        (M2.compare Int.compare)
          (match M0.find_opt (match v__pk_row with f, _ -> f) (match !s_waiting with f, _ -> f) with
          | None -> M2.empty
          | Some v__r -> M2.update v__r Rt.incr M2.empty)
          M2.empty
        = 0
      then begin
        s_waiting :=
          ( (let v__acc = match !s_waiting with f, _ -> f in
             let v__tup =
               ( (match v_q with f, _, _, _ -> f),
                 (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
             in
             M0.add (match v__tup with f, _ -> f) v__tup v__acc),
            let v__acc = match !s_waiting with _, f -> f in
            let v__tup =
              ( (match v_q with f, _, _, _ -> f),
                (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
            in
            M1.add
              (match v__tup with _, f -> f)
              (M2.update v__tup Rt.incr
                 (match M1.find_opt (match v__tup with _, f -> f) v__acc with
                 | None -> M2.empty
                 | Some v__b -> v__b))
              v__acc )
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
          (List.concat_map
             (fun (v, n) -> List.init n (fun _ -> v))
             (M3.bindings
                (M2.fold
                   (fun v_w n acc ->
                     M3.union
                       (fun _ a b -> Some (a + b))
                       acc
                       (M3.map
                          (fun k -> k * n)
                          (M3.update ((match v_w with _, f -> f), v_w) Rt.incr M3.empty)))
                   (M1.fold
                      (fun _ v__b acc -> M2.union (fun _ a b -> Some (a + b)) acc v__b)
                      (Rt.dict_range M1.split M1.add
                         (match !s_waiting with _, f -> f)
                         None
                         (Some ((match v_q with _, _, f, _ -> f) + 1)))
                      M2.empty)
                   M3.empty)))
      in
      s_waiting :=
        ( List.fold_left
            (fun v__acc v__tup -> M0.remove (match v__tup with f, _ -> f) v__acc)
            (match !s_waiting with f, _ -> f)
            (List.rev
               (List.concat_map
                  (fun (v, n) -> List.init n (fun _ -> v))
                  (M2.bindings
                     (M1.fold
                        (fun _ v__b acc -> M2.union (fun _ a b -> Some (a + b)) acc v__b)
                        (Rt.dict_range M1.split M1.add
                           (match !s_waiting with _, f -> f)
                           None
                           (Some ((match v_q with _, _, f, _ -> f) + 1)))
                        M2.empty)))),
          Rt.dict_range M1.split M1.add
            (match !s_waiting with _, f -> f)
            (Some ((match v_q with _, _, f, _ -> f) + 1))
            None );
      emit (Option.map fst (M1.min_binding_opt (match !s_waiting with _, f -> f)), v_ready)
    end
    else begin
      ()
    end
    end
