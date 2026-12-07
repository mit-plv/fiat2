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

type query = string * string * string * string
type answer = S0.t

let init () =
  let s_entries =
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
              (List.rev (Rt.words " " (match v__tup with _, f -> f))))
          M1.empty (List.rev []) )
  in
  s_entries

let step s_entries (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, f, _, _ -> f) = "save" then begin
    s_entries :=
      ( (let v__acc = match !s_entries with f, _ -> f in
         let v__tup = ((match v_q with f, _, _, _ -> f), match v_q with _, _, _, f -> f) in
         M1.add (match v__tup with f, _ -> f) v__tup v__acc),
        let v__acc =
          match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_entries with f, _ -> f) with
          | None -> ( match !s_entries with _, f -> f)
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
                (match !s_entries with _, f -> f)
                (List.rev (Rt.words " " (match v__r with _, f -> f)))
        in
        let v__tup = ((match v_q with f, _, _, _ -> f), match v_q with _, _, _, f -> f) in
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
          (List.rev (Rt.words " " (match v__tup with _, f -> f))) )
  end
  else
    begin if (match v_q with _, f, _, _ -> f) = "remove" then begin
      s_entries :=
        ( M1.remove (match v_q with f, _, _, _ -> f) (match !s_entries with f, _ -> f),
          match M1.find_opt (match v_q with f, _, _, _ -> f) (match !s_entries with f, _ -> f) with
          | None -> ( match !s_entries with _, f -> f)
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
                (match !s_entries with _, f -> f)
                (List.rev (Rt.words " " (match v__r with _, f -> f))) )
    end
    else
      begin if (match v_q with _, f, _, _ -> f) = "search" then begin
        emit
          (let v__qs = S1.of_list (Rt.trigrams ("  " ^ (match v_q with _, _, f, _ -> f) ^ " ")) in
           S2.fold
             (fun v__e acc ->
               S0.union acc
                 (if not ((match v__e with _, f -> f) * 10 < 3 * S1.cardinal v__qs) then
                    match M1.find_opt (match v__e with f, _ -> f) (match !s_entries with f, _ -> f) with
                    | None -> S0.empty
                    | Some v_e ->
                        if
                          let v_qset =
                            S1.of_list (Rt.trigrams ("  " ^ (match v_q with _, _, f, _ -> f) ^ " "))
                          in
                          let v_qnum = S1.cardinal v_qset in
                          List.fold_left
                            (fun v_found v_wd ->
                              v_found
                              ||
                              let v_wset = S1.of_list (Rt.trigrams ("  " ^ v_wd ^ " ")) in
                              let v_shared = S1.cardinal (S1.inter v_qset v_wset) in
                              not (v_shared * 10 < 3 * (v_qnum + S1.cardinal v_wset - v_shared)))
                            false
                            (List.rev (Rt.words " " (match v_e with _, f -> f)))
                        then S0.add v_e S0.empty
                        else S0.empty
                  else S0.empty))
             (M2.fold
                (fun v _ s -> S2.add v s)
                (M1.fold
                   (fun _ v b -> M2.update v Rt.incr b)
                   (List.fold_left
                      (fun v__c v__g ->
                        match M1.find_opt v__g (match !s_entries with _, f -> f) with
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
             S0.empty)
      end
      else begin
        ()
      end
      end
    end
