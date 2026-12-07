module K0 = struct
  type t = string * string

  let compare = fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> String.compare a1 b1 | c -> c
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

module K1 = struct
  type t = string

  let compare = String.compare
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
  type t = string * (string * string)

  let compare =
   fun (a0, a1) (b0, b1) ->
    match String.compare a0 b0 with
    | 0 ->
        (fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> String.compare a1 b1 | c -> c) a1 b1
    | c -> c
end

module M3 = Map.Make (K3)
module S3 = Set.Make (K3)

type query = string * string * string * string
type answer = (string * string) option * S0.t

let init () =
  let s_users =
    ref
      ( List.fold_left
          (fun v__acc v__tup -> M1.add (match v__tup with f, _ -> f) v__tup v__acc)
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            List.fold_left
              (fun v__wacc v__w ->
                List.fold_left
                  (fun v__gacc v__g ->
                    M1.add v__g
                      (S1.add
                         (match v__tup with f, _ -> f)
                         (match M1.find_opt v__g v__gacc with None -> S1.empty | Some v__s -> v__s))
                      v__gacc)
                  v__wacc
                  (List.rev (Rt.trigrams ("  " ^ v__w ^ " "))))
              v__acc
              (List.rev (Rt.words "" (match v__tup with _, f -> f))))
          M1.empty (List.rev []),
        List.fold_left
          (fun v__acc v__tup ->
            M1.add
              (match v__tup with _, f -> f)
              (M0.update v__tup Rt.incr
                 (match M1.find_opt (match v__tup with _, f -> f) v__acc with
                 | None -> M0.empty
                 | Some v__b -> v__b))
              v__acc)
          M1.empty (List.rev []) )
  in
  s_users

let step s_users (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, f, _ -> f) = "add" then
    begin if
      let v__pk_row = ((match v_q with f, _, _, _ -> f), match v_q with _, f, _, _ -> f) in
      (M0.compare Int.compare)
        (match M1.find_opt (match v__pk_row with f, _ -> f) (match !s_users with f, _, _ -> f) with
        | None -> M0.empty
        | Some v__r -> M0.update v__r Rt.incr M0.empty)
        M0.empty
      = 0
    then begin
      s_users :=
        ( (let v__acc = match !s_users with f, _, _ -> f in
           let v__tup = ((match v_q with f, _, _, _ -> f), match v_q with _, f, _, _ -> f) in
           M1.add (match v__tup with f, _ -> f) v__tup v__acc),
          (let v__acc = match !s_users with _, f, _ -> f in
           let v__tup = ((match v_q with f, _, _, _ -> f), match v_q with _, f, _, _ -> f) in
           List.fold_left
             (fun v__wacc v__w ->
               List.fold_left
                 (fun v__gacc v__g ->
                   M1.add v__g
                     (S1.add
                        (match v__tup with f, _ -> f)
                        (match M1.find_opt v__g v__gacc with None -> S1.empty | Some v__s -> v__s))
                     v__gacc)
                 v__wacc
                 (List.rev (Rt.trigrams ("  " ^ v__w ^ " "))))
             v__acc
             (List.rev (Rt.words "" (match v__tup with _, f -> f)))),
          let v__acc = match !s_users with _, _, f -> f in
          let v__tup = ((match v_q with f, _, _, _ -> f), match v_q with _, f, _, _ -> f) in
          M1.add
            (match v__tup with _, f -> f)
            (M0.update v__tup Rt.incr
               (match M1.find_opt (match v__tup with _, f -> f) v__acc with
               | None -> M0.empty
               | Some v__b -> v__b))
            v__acc )
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, f, _ -> f) = "remove" then begin
      s_users :=
        ( M1.remove (match v_q with f, _, _, _ -> f) (match !s_users with f, _, _ -> f),
          (match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_users with f, _, _ -> f) with
          | None -> ( match !s_users with _, f, _ -> f)
          | Some v__r ->
              List.fold_left
                (fun v__wacc v__w ->
                  List.fold_left
                    (fun v__gacc v__g ->
                      match M1.find_opt v__g v__gacc with
                      | None -> v__gacc
                      | Some v__s ->
                          let v__s = S1.diff v__s (S1.add (match v__r with f, _ -> f) S1.empty) in
                          if S1.compare v__s S1.empty = 0 then M1.remove v__g v__gacc
                          else M1.add v__g v__s v__gacc)
                    v__wacc
                    (List.rev (Rt.trigrams ("  " ^ v__w ^ " "))))
                (match !s_users with _, f, _ -> f)
                (List.rev (Rt.words "" (match v__r with _, f -> f)))),
          match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_users with f, _, _ -> f) with
          | None -> ( match !s_users with _, _, f -> f)
          | Some v__tup -> (
              let v__acc = match !s_users with _, _, f -> f in
              match M1.find_opt (match v__tup with _, f -> f) v__acc with
              | None -> v__acc
              | Some v__b ->
                  let v__b =
                    M0.fold (fun v k b -> M0.update v (Rt.decr k) b) (M0.update v__tup Rt.incr M0.empty) v__b
                  in
                  if (M0.compare Int.compare) v__b M0.empty = 0 then
                    M1.remove (match v__tup with _, f -> f) v__acc
                  else M1.add (match v__tup with _, f -> f) v__b v__acc) )
    end
    else
      begin if (match v_q with _, _, f, _ -> f) = "find" then begin
        emit
          ( (match M1.find_opt (match v_q with _, _, _, f -> f) (match !s_users with f, _, _ -> f) with
            | None ->
                List.fold_left
                  (fun v_found v_u -> Some v_u)
                  None
                  (List.rev
                     (List.concat_map
                        (fun v_p -> (match v_p with _, f -> f) :: [])
                        (List.concat_map
                           (fun (v, n) -> List.init n (fun _ -> v))
                           (M3.bindings
                              (M0.fold
                                 (fun v_u n acc ->
                                   M3.union
                                     (fun _ a b -> Some (a + b))
                                     acc
                                     (M3.map
                                        (fun k -> k * n)
                                        (M3.update ((match v_u with f, _ -> f), v_u) Rt.incr M3.empty)))
                                 (match
                                    M1.find_opt
                                      (match v_q with _, _, _, f -> f)
                                      (match !s_users with _, _, f -> f)
                                  with
                                 | None -> M0.empty
                                 | Some v__b -> v__b)
                                 M3.empty)))))
            | Some v_u -> Some v_u),
            S0.empty )
      end
      else
        begin if (match v_q with _, _, f, _ -> f) = "suggest" then begin
          emit
            ( None,
              if
                0 < S1.cardinal (S1.of_list (Rt.trigrams (match v_q with _, _, _, f -> f)))
                && (Rt.cmp_list String.compare)
                     (Rt.words "" (match v_q with _, _, _, f -> f))
                     ((match v_q with _, _, _, f -> f) :: [])
                   = 0
              then
                let v__qs = S1.of_list (Rt.trigrams (match v_q with _, _, _, f -> f)) in
                S2.fold
                  (fun v__e acc ->
                    S0.union acc
                      (if not ((match v__e with _, f -> f) * 1 < 1 * S1.cardinal v__qs) then
                         match
                           M1.find_opt (match v__e with f, _ -> f) (match !s_users with f, _, _ -> f)
                         with
                         | None -> S0.empty
                         | Some v_u ->
                             if Rt.contains (match v_u with _, f -> f) (match v_q with _, _, _, f -> f)
                             then S0.add v_u S0.empty
                             else S0.empty
                       else S0.empty))
                  (M2.fold
                     (fun v _ s -> S2.add v s)
                     (M1.fold
                        (fun _ v b -> M2.update v Rt.incr b)
                        (List.fold_left
                           (fun v__c v__g ->
                             match M1.find_opt v__g (match !s_users with _, f, _ -> f) with
                             | None -> v__c
                             | Some v__s ->
                                 List.fold_left
                                   (fun v__d v__k ->
                                     M1.add v__k
                                       ( v__k,
                                         (match M1.find_opt v__k v__d with
                                           | None -> 0
                                           | Some v__m -> ( match v__m with _, f -> f))
                                         + 1 )
                                       v__d)
                                   v__c
                                   (List.rev (S1.elements v__s)))
                           M1.empty
                           (List.rev (S1.elements v__qs)))
                        M2.empty)
                     S2.empty)
                  S0.empty
              else
                M0.fold
                  (fun v _ s -> S0.add v s)
                  (M1.fold
                     (fun _ v_u acc ->
                       M0.union
                         (fun _ a b -> Some (a + b))
                         acc
                         (if Rt.contains (match v_u with _, f -> f) (match v_q with _, _, _, f -> f) then
                            M0.update v_u Rt.incr M0.empty
                          else M0.empty))
                     (match !s_users with f, _, _ -> f)
                     M0.empty)
                  S0.empty )
        end
        else begin
          ()
        end
        end
      end
    end
