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

type query = string * string * string * string
type answer = int * int M0.t * (string * string * string) option

let init () =
  let s_items = ref [] in
  s_items

let step s_items (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f -> f) = "update" then
    begin if
      (let v__new =
         ( (match v_q with f, _, _, _ -> f),
           (match v_q with _, f, _, _ -> f),
           match v_q with _, _, f, _ -> f )
         :: List.concat_map
              (fun v_o ->
                if not ((match v_o with f, _, _ -> f) = match v_q with f, _, _, _ -> f) then v_o :: []
                else [])
              !s_items
       in
       List.fold_left
         (fun v__acc v__r ->
           if
             List.length
               (List.concat_map
                  (fun v__r2 ->
                    if (match v__r2 with f, _, _ -> f) = match v__r with f, _, _ -> f then v__r2 :: []
                    else [])
                  v__new)
             = 1
           then v__acc
           else false)
         true (List.rev v__new))
      && true
    then begin
      s_items :=
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, f, _, _ -> f),
          match v_q with _, _, f, _ -> f )
        :: List.concat_map
             (fun v_o ->
               if not ((match v_o with f, _, _ -> f) = match v_q with f, _, _, _ -> f) then v_o :: []
               else [])
             !s_items
    end
    else begin
      ()
    end
    end
  else
    begin if (match v_q with _, _, _, f -> f) = "delete" then
      begin if
        (let v__new =
           List.concat_map
             (fun v_o ->
               if not ((match v_o with f, _, _ -> f) = match v_q with f, _, _, _ -> f) then v_o :: []
               else [])
             !s_items
         in
         List.fold_left
           (fun v__acc v__r ->
             if
               List.length
                 (List.concat_map
                    (fun v__r2 ->
                      if (match v__r2 with f, _, _ -> f) = match v__r with f, _, _ -> f then v__r2 :: []
                      else [])
                    v__new)
               = 1
             then v__acc
             else false)
           true (List.rev v__new))
        && true
      then begin
        s_items :=
          List.concat_map
            (fun v_o ->
              if not ((match v_o with f, _, _ -> f) = match v_q with f, _, _, _ -> f) then v_o :: []
              else [])
            !s_items
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, _, _, f -> f) = "get" then begin
        emit
          ( 0,
            M0.empty,
            List.fold_left
              (fun v_found v_o -> Some v_o)
              None
              (List.rev
                 (List.concat_map
                    (fun v_o ->
                      if (match v_o with f, _, _ -> f) = match v_q with f, _, _, _ -> f then v_o :: []
                      else [])
                    !s_items)) )
      end
      else
        begin if (match v_q with _, _, _, f -> f) = "by_namespace" then begin
          emit
            ( 0,
              List.fold_left
                (fun b v -> M0.update v Rt.incr b)
                M0.empty
                (List.concat_map
                   (fun v_o ->
                     if (match v_o with _, f, _ -> f) = match v_q with _, f, _, _ -> f then v_o :: []
                     else [])
                   !s_items),
              None )
        end
        else
          begin if (match v_q with _, _, _, f -> f) = "count" then begin
            emit
              ( List.length
                  (List.concat_map
                     (fun v_o ->
                       if (match v_o with _, f, _ -> f) = match v_q with _, f, _, _ -> f then v_o :: []
                       else [])
                     !s_items),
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
