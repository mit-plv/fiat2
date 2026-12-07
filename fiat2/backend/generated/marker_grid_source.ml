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

type query = int * string * int * int
type answer = int M0.t

let init () =
  let s_markers = ref [] in
  s_markers

let step s_markers (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, f, _, _ -> f) = "add" then
    begin if
      (let v__new =
         ( (match v_q with f, _, _, _ -> f),
           (match v_q with _, _, f, _ -> f),
           match v_q with _, _, _, f -> f )
         :: !s_markers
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
      s_markers :=
        ( (match v_q with f, _, _, _ -> f),
          (match v_q with _, _, f, _ -> f),
          match v_q with _, _, _, f -> f )
        :: !s_markers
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
             (fun v_m ->
               if not ((match v_m with f, _, _ -> f) = match v_q with f, _, _, _ -> f) then v_m :: []
               else [])
             !s_markers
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
        s_markers :=
          List.concat_map
            (fun v_m ->
              if not ((match v_m with f, _, _ -> f) = match v_q with f, _, _, _ -> f) then v_m :: []
              else [])
            !s_markers
      end
      else begin
        ()
      end
      end
    else
      begin if (match v_q with _, f, _, _ -> f) = "move" then
        begin if
          (let v__new =
             List.concat_map
               (fun v_m ->
                 (if (match v_m with f, _, _ -> f) = match v_q with f, _, _, _ -> f then
                    ( (match v_m with f, _, _ -> f),
                      (match v_q with _, _, f, _ -> f),
                      match v_q with _, _, _, f -> f )
                  else v_m)
                 :: [])
               !s_markers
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
          s_markers :=
            List.concat_map
              (fun v_m ->
                (if (match v_m with f, _, _ -> f) = match v_q with f, _, _, _ -> f then
                   ( (match v_m with f, _, _ -> f),
                     (match v_q with _, _, f, _ -> f),
                     match v_q with _, _, _, f -> f )
                 else v_m)
                :: [])
              !s_markers
        end
        else begin
          ()
        end
        end
      else
        begin if (match v_q with _, f, _, _ -> f) = "near" then begin
          let v_near =
            List.fold_left
              (fun b v -> M0.update v Rt.incr b)
              M0.empty
              (List.concat_map
                 (fun v_m ->
                   if
                     not
                       (80 * 80
                       < ((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                         * ((match v_m with _, f, _ -> f) - match v_q with _, _, f, _ -> f)
                         + ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f)
                           * ((match v_m with _, _, f -> f) - match v_q with _, _, _, f -> f))
                   then v_m :: []
                   else [])
                 !s_markers)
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
