module K0 = struct
  type t = int

  let compare = Int.compare
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = string * int * string

  let compare =
   fun (a0, a1, a2) (b0, b1, b2) ->
    match String.compare a0 b0 with
    | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
    | c -> c
end

module M1 = Map.Make (K1)
module S1 = Set.Make (K1)

module K2 = struct
  type t = int * (string * int * string)

  let compare =
   fun (a0, a1) (b0, b1) ->
    match Int.compare a0 b0 with
    | 0 ->
        (fun (a0, a1, a2) (b0, b1, b2) ->
          match String.compare a0 b0 with
          | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
          | c -> c)
          a1 b1
    | c -> c
end

module M2 = Map.Make (K2)
module S2 = Set.Make (K2)

module K3 = struct
  type t = int M1.t

  let compare = M1.compare Int.compare
end

module M3 = Map.Make (K3)
module S3 = Set.Make (K3)

type query = int * string * int * string * int * int * string
type answer = (string * int * string) list

let init () =
  let s_windows =
    ref
      (List.fold_left
         (fun v__acc v__tup ->
           M0.add
             (match v__tup with _, f, _ -> f)
             (M1.update v__tup Rt.incr
                (match M0.find_opt (match v__tup with _, f, _ -> f) v__acc with
                | None -> M1.empty
                | Some v__b -> v__b))
             v__acc)
         M0.empty (List.rev []))
  in
  s_windows

let step s_windows (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f, _, _, _ -> f) = "put" then begin
    s_windows :=
      let v__acc = !s_windows in
      let v__tup =
        ( (match v_q with _, f, _, _, _, _, _ -> f),
          (match v_q with _, _, _, _, f, _, _ -> f),
          match v_q with _, _, _, _, _, _, f -> f )
      in
      M0.add
        (match v__tup with _, f, _ -> f)
        (M1.update v__tup Rt.incr
           (match M0.find_opt (match v__tup with _, f, _ -> f) v__acc with
           | None -> M1.empty
           | Some v__b -> v__b))
        v__acc
  end
  else
    begin if (match v_q with _, _, _, f, _, _, _ -> f) = "fetch_all" then begin
      emit
        (List.concat_map
           (fun v_p -> (match v_p with _, f -> f) :: [])
           (List.concat_map
              (fun (v, n) -> List.init n (fun _ -> v))
              (M2.bindings
                 (M1.fold
                    (fun v_w n acc ->
                      M2.union
                        (fun _ a b -> Some (a + b))
                        acc
                        (M2.map
                           (fun k -> k * n)
                           (M2.update ((match v_w with _, f, _ -> f), v_w) Rt.incr M2.empty)))
                    (M3.fold
                       (fun v__b n acc ->
                         M1.union (fun _ a b -> Some (a + b)) acc (M1.map (fun k -> k * n) v__b))
                       (M0.fold
                          (fun _ v b -> M3.update v Rt.incr b)
                          (Rt.dict_range M0.split M0.add !s_windows
                             (Some (match v_q with f, _, _, _, _, _, _ -> f))
                             (Some (match v_q with _, _, _, _, _, f, _ -> f)))
                          M3.empty)
                       M1.empty)
                    M2.empty))))
    end
    else
      begin if (match v_q with _, _, _, f, _, _, _ -> f) = "fetch" then begin
        emit
          (List.concat_map
             (fun v_p -> (match v_p with _, f -> f) :: [])
             (List.concat_map
                (fun (v, n) -> List.init n (fun _ -> v))
                (M2.bindings
                   (M1.fold
                      (fun v_w n acc ->
                        M2.union
                          (fun _ a b -> Some (a + b))
                          acc
                          (M2.map
                             (fun k -> k * n)
                             (M2.update ((match v_w with _, f, _ -> f), v_w) Rt.incr M2.empty)))
                      (M1.fold
                         (fun v_w n acc ->
                           M1.union
                             (fun _ a b -> Some (a + b))
                             acc
                             (M1.map
                                (fun k -> k * n)
                                (if
                                   (match v_w with f, _, _ -> f) = match v_q with _, f, _, _, _, _, _ -> f
                                 then M1.update v_w Rt.incr M1.empty
                                 else M1.empty)))
                         (M3.fold
                            (fun v__b n acc ->
                              M1.union (fun _ a b -> Some (a + b)) acc (M1.map (fun k -> k * n) v__b))
                            (M0.fold
                               (fun _ v b -> M3.update v Rt.incr b)
                               (Rt.dict_range M0.split M0.add !s_windows
                                  (Some (match v_q with f, _, _, _, _, _, _ -> f))
                                  (Some (match v_q with _, _, _, _, _, f, _ -> f)))
                               M3.empty)
                            M1.empty)
                         M1.empty)
                      M2.empty))))
      end
      else
        begin if (match v_q with _, _, _, f, _, _, _ -> f) = "expire" then begin
          s_windows :=
            Rt.dict_range M0.split M0.add !s_windows (Some (match v_q with _, _, f, _, _, _, _ -> f)) None
        end
        else begin
          ()
        end
        end
      end
    end
