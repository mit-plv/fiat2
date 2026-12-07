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

type query = string * string * string * string
type answer = S0.t

let init () =
  let s_entries = ref [] in
  s_entries

let step s_entries (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, f, _, _ -> f) = "save" then
    begin if
      (let v__new =
         ((match v_q with f, _, _, _ -> f), match v_q with _, _, _, f -> f)
         :: List.concat_map
              (fun v_e ->
                if not ((match v_e with f, _ -> f) = match v_q with f, _, _, _ -> f) then v_e :: []
                else [])
              !s_entries
       in
       List.fold_left
         (fun v__acc v__r ->
           if
             List.length
               (List.concat_map
                  (fun v__r2 ->
                    if (match v__r2 with f, _ -> f) = match v__r with f, _ -> f then v__r2 :: [] else [])
                  v__new)
             = 1
           then v__acc
           else false)
         true (List.rev v__new))
      && true
    then begin
      s_entries :=
        ((match v_q with f, _, _, _ -> f), match v_q with _, _, _, f -> f)
        :: List.concat_map
             (fun v_e ->
               if not ((match v_e with f, _ -> f) = match v_q with f, _, _, _ -> f) then v_e :: [] else [])
             !s_entries
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, f, _, _ -> f) = "remove" then
      begin if
        (let v__new =
           List.concat_map
             (fun v_e ->
               if not ((match v_e with f, _ -> f) = match v_q with f, _, _, _ -> f) then v_e :: [] else [])
             !s_entries
         in
         List.fold_left
           (fun v__acc v__r ->
             if
               List.length
                 (List.concat_map
                    (fun v__r2 ->
                      if (match v__r2 with f, _ -> f) = match v__r with f, _ -> f then v__r2 :: [] else [])
                    v__new)
               = 1
             then v__acc
             else false)
           true (List.rev v__new))
        && true
      then begin
        s_entries :=
          List.concat_map
            (fun v_e ->
              if not ((match v_e with f, _ -> f) = match v_q with f, _, _, _ -> f) then v_e :: [] else [])
            !s_entries
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, f, _, _ -> f) = "search" then begin
        emit
          (S0.of_list
             (List.concat_map
                (fun v_e ->
                  if
                    let v_qset = S1.of_list (Rt.trigrams ("  " ^ (match v_q with _, _, f, _ -> f) ^ " ")) in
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
                  then v_e :: []
                  else [])
                !s_entries))
      end
      else begin
        ()
      end
      end
    end
