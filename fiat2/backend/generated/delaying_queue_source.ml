type query = string * int * int * string
type answer = int option * (string * int) list

let init () =
  let s_waiting = ref [] in
  s_waiting

let step s_waiting (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "add_after" then
    begin if (match v_q with _, f, _, _ -> f) < 1 then begin
      emit
        ( List.fold_left
            (fun v_acc v_v ->
              match v_acc with None -> Some v_v | Some v_x -> if v_v < v_x then Some v_v else v_acc)
            None
            (List.rev (List.concat_map (fun v_w -> (match v_w with _, f -> f) :: []) !s_waiting)),
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
          :: [] )
    end
    else begin
      if
        (let v__new =
           List.concat_map
             (fun v_w ->
               (if (match v_w with f, _ -> f) = match v_q with f, _, _, _ -> f then
                  ( (match v_w with f, _ -> f),
                    if
                      ((match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f)
                      < match v_w with _, f -> f
                    then (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f
                    else match v_w with _, f -> f )
                else v_w)
               :: [])
             !s_waiting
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
        s_waiting :=
          List.concat_map
            (fun v_w ->
              (if (match v_w with f, _ -> f) = match v_q with f, _, _, _ -> f then
                 ( (match v_w with f, _ -> f),
                   if
                     ((match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f)
                     < match v_w with _, f -> f
                   then (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f
                   else match v_w with _, f -> f )
               else v_w)
              :: [])
            !s_waiting
      end
      else begin
        ()
      end;
      if
        (let v__new =
           ( (match v_q with f, _, _, _ -> f),
             (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
           :: !s_waiting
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
        s_waiting :=
          ( (match v_q with f, _, _, _ -> f),
            (match v_q with _, _, f, _ -> f) + match v_q with _, f, _, _ -> f )
          :: !s_waiting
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
                (fun v_w ->
                  if (match v_w with _, f -> f) < (match v_q with _, _, f, _ -> f) + 1 then
                    ((match v_w with _, f -> f), v_w) :: []
                  else [])
                !s_waiting))
      in
      if
        (let v__new =
           List.concat_map
             (fun v_w ->
               if not ((match v_w with _, f -> f) < (match v_q with _, _, f, _ -> f) + 1) then v_w :: []
               else [])
             !s_waiting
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
        s_waiting :=
          List.concat_map
            (fun v_w ->
              if not ((match v_w with _, f -> f) < (match v_q with _, _, f, _ -> f) + 1) then v_w :: []
              else [])
            !s_waiting
      end
      else begin
        ()
      end;
      emit
        ( List.fold_left
            (fun v_acc v_v ->
              match v_acc with None -> Some v_v | Some v_x -> if v_v < v_x then Some v_v else v_acc)
            None
            (List.rev (List.concat_map (fun v_w -> (match v_w with _, f -> f) :: []) !s_waiting)),
          v_ready )
    end
    else begin
      ()
    end
    end
