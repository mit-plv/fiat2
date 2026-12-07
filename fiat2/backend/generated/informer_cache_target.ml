module K0 = struct
  type t = string * string * string

  let compare =
   fun (a0, a1, a2) (b0, b1, b2) ->
    match String.compare a0 b0 with
    | 0 -> ( match String.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
    | c -> c
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = string

  let compare = String.compare
end

module M1 = Map.Make (K1)
module S1 = Set.Make (K1)

type query = string * string * string * string
type answer = int * int M0.t * (string * string * string) option

let init () =
  let s_items =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M1.add (match v__tup with f, _, _ -> f) v__tup v__acc)
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.add
              (match v__tup with _, f, _ -> f)
              (M0.update v__tup Rt.incr
                 (match M1.find_opt (match v__tup with _, f, _ -> f) v__acc with
                 | None -> M0.empty
                 | Some v__b -> v__b))
              v__acc)
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.add
              (match v__tup with _, f, _ -> f)
              ((match M1.find_opt (match v__tup with _, f, _ -> f) v__acc with
                 | None -> 0
                 | Some v__n -> v__n)
              + 1)
              v__acc)
          M1.empty (List.rev []) )
  in
  s_items

let step s_items (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "update" then begin
    s_items :=
      ( (let v__acc = match !s_items with f, _, _ -> f in
         let v__tup =
           ( (match v_q with f, _, _, _ -> f),
             (match v_q with _, f, _, _ -> f),
             match v_q with _, _, f, _ -> f )
         in
         M1.add (match v__tup with f, _, _ -> f) v__tup v__acc),
        (let v__acc =
           match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_items with f, _, _ -> f) with
           | None -> ( match !s_items with _, f, _ -> f)
           | Some v__tup -> (
               let v__acc = match !s_items with _, f, _ -> f in
               match M1.find_opt (match v__tup with _, f, _ -> f) v__acc with
               | None -> v__acc
               | Some v__b ->
                   let v__b =
                     M0.fold (fun v k b -> M0.update v (Rt.decr k) b) (M0.update v__tup Rt.incr M0.empty) v__b
                   in
                   if (M0.compare Int.compare) v__b M0.empty = 0 then
                     M1.remove (match v__tup with _, f, _ -> f) v__acc
                   else M1.add (match v__tup with _, f, _ -> f) v__b v__acc)
         in
         let v__tup =
           ( (match v_q with f, _, _, _ -> f),
             (match v_q with _, f, _, _ -> f),
             match v_q with _, _, f, _ -> f )
         in
         M1.add
           (match v__tup with _, f, _ -> f)
           (M0.update v__tup Rt.incr
              (match M1.find_opt (match v__tup with _, f, _ -> f) v__acc with
              | None -> M0.empty
              | Some v__b -> v__b))
           v__acc),
        let v__acc =
          match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_items with f, _, _ -> f) with
          | None -> ( match !s_items with _, _, f -> f)
          | Some v__r -> (
              let v__acc = match !s_items with _, _, f -> f in
              match M1.find_opt (match v__r with _, f, _ -> f) v__acc with
              | None -> v__acc
              | Some v__n ->
                  if v__n = 1 then M1.remove (match v__r with _, f, _ -> f) v__acc
                  else M1.add (match v__r with _, f, _ -> f) (v__n - 1) v__acc)
        in
        let v__tup =
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, f, _, _ -> f),
            match v_q with _, _, f, _ -> f )
        in
        M1.add
          (match v__tup with _, f, _ -> f)
          ((match M1.find_opt (match v__tup with _, f, _ -> f) v__acc with None -> 0 | Some v__n -> v__n)
          + 1)
          v__acc )
  end
  else
    begin if (match v_q with _, _, _, f -> f) = "delete" then begin
      s_items :=
        ( M1.remove (match v_q with f, _, _, _ -> f) (match !s_items with f, _, _ -> f),
          (match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_items with f, _, _ -> f) with
          | None -> ( match !s_items with _, f, _ -> f)
          | Some v__tup -> (
              let v__acc = match !s_items with _, f, _ -> f in
              match M1.find_opt (match v__tup with _, f, _ -> f) v__acc with
              | None -> v__acc
              | Some v__b ->
                  let v__b =
                    M0.fold (fun v k b -> M0.update v (Rt.decr k) b) (M0.update v__tup Rt.incr M0.empty) v__b
                  in
                  if (M0.compare Int.compare) v__b M0.empty = 0 then
                    M1.remove (match v__tup with _, f, _ -> f) v__acc
                  else M1.add (match v__tup with _, f, _ -> f) v__b v__acc)),
          match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_items with f, _, _ -> f) with
          | None -> ( match !s_items with _, _, f -> f)
          | Some v__r -> (
              let v__acc = match !s_items with _, _, f -> f in
              match M1.find_opt (match v__r with _, f, _ -> f) v__acc with
              | None -> v__acc
              | Some v__n ->
                  if v__n = 1 then M1.remove (match v__r with _, f, _ -> f) v__acc
                  else M1.add (match v__r with _, f, _ -> f) (v__n - 1) v__acc) )
    end
    else
      begin if (match v_q with _, _, _, f -> f) = "get" then begin
        emit (0, M0.empty, M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_items with f, _, _ -> f))
      end
      else
        begin if (match v_q with _, _, _, f -> f) = "by_namespace" then begin
          emit
            ( 0,
              (match M1.find_opt (match v_q with _, f, _, _ -> f) (match !s_items with _, f, _ -> f) with
              | None -> M0.empty
              | Some v__b -> v__b),
              None )
        end
        else
          begin if (match v_q with _, _, _, f -> f) = "count" then begin
            emit
              ( (match M1.find_opt (match v_q with _, f, _, _ -> f) (match !s_items with _, _, f -> f) with
                | None -> 0
                | Some v__n -> v__n),
                M0.empty,
                None )
          end
          else begin
            ()
          end
          end
        end
      end
    end
