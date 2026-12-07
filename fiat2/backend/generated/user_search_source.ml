module K0 = struct
  type t = string * string

  let compare = fun (a0, a1) (b0, b1) -> match String.compare a0 b0 with 0 -> String.compare a1 b1 | c -> c
end

module M0 = Map.Make (K0)
module S0 = Set.Make (K0)

type query = string * string * string * string
type answer = (string * string) option * S0.t

let init () =
  let s_users = ref [] in
  s_users

let step s_users (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, f, _ -> f) = "add" then
    begin if
      (let v__new = ((match v_q with f, _, _, _ -> f), match v_q with _, f, _, _ -> f) :: !s_users in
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
      s_users := ((match v_q with f, _, _, _ -> f), match v_q with _, f, _, _ -> f) :: !s_users
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, f, _ -> f) = "remove" then
      begin if
        (let v__new =
           List.concat_map
             (fun v_u ->
               if not ((match v_u with f, _ -> f) = match v_q with f, _, _, _ -> f) then v_u :: [] else [])
             !s_users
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
        s_users :=
          List.concat_map
            (fun v_u ->
              if not ((match v_u with f, _ -> f) = match v_q with f, _, _, _ -> f) then v_u :: [] else [])
            !s_users
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, _, f, _ -> f) = "find" then begin
        emit
          ( (match
               List.fold_left
                 (fun v_found v_u -> Some v_u)
                 None
                 (List.rev
                    (List.concat_map
                       (fun v_u ->
                         if (match v_u with f, _ -> f) = match v_q with _, _, _, f -> f then v_u :: []
                         else [])
                       !s_users))
             with
            | None ->
                List.fold_left
                  (fun v_found v_u -> Some v_u)
                  None
                  (List.rev
                     (List.concat_map
                        (fun v_p -> (match v_p with _, f -> f) :: [])
                        (List.stable_sort
                           (fun (a0, a1) (b0, b1) ->
                             match String.compare a0 b0 with
                             | 0 ->
                                 (fun (a0, a1) (b0, b1) ->
                                   match String.compare a0 b0 with 0 -> String.compare a1 b1 | c -> c)
                                   a1 b1
                             | c -> c)
                           (List.concat_map
                              (fun v_u ->
                                if (match v_u with _, f -> f) = match v_q with _, _, _, f -> f then
                                  ((match v_u with f, _ -> f), v_u) :: []
                                else [])
                              !s_users))))
            | Some v_u -> Some v_u),
            S0.empty )
      end
      else
        begin if (match v_q with _, _, f, _ -> f) = "suggest" then begin
          emit
            ( None,
              S0.of_list
                (List.concat_map
                   (fun v_u ->
                     if Rt.contains (match v_u with _, f -> f) (match v_q with _, _, _, f -> f) then v_u :: []
                     else [])
                   !s_users) )
        end
        else begin
          ()
        end
        end
      end
    end
