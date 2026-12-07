type query = int * string * int * string * int * int * string
type answer = (string * int * string) list

let init () =
  let s_windows = ref [] in
  s_windows

let step s_windows (v_q : query) (emit : answer -> unit) =
  if (match v_q with _, _, _, f, _, _, _ -> f) = "put" then begin
    s_windows :=
      ( (match v_q with _, f, _, _, _, _, _ -> f),
        (match v_q with _, _, _, _, f, _, _ -> f),
        match v_q with _, _, _, _, _, _, f -> f )
      :: !s_windows
  end
  else
    begin if (match v_q with _, _, _, f, _, _, _ -> f) = "fetch_all" then begin
      emit
        (List.concat_map
           (fun v_p -> (match v_p with _, f -> f) :: [])
           (List.stable_sort
              (fun (a0, a1) (b0, b1) ->
                match Int.compare a0 b0 with
                | 0 ->
                    (fun (a0, a1, a2) (b0, b1, b2) ->
                      match String.compare a0 b0 with
                      | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
                      | c -> c)
                      a1 b1
                | c -> c)
              (List.concat_map
                 (fun v_w ->
                   if
                     (not ((match v_w with _, f, _ -> f) < match v_q with f, _, _, _, _, _, _ -> f))
                     && (match v_w with _, f, _ -> f) < match v_q with _, _, _, _, _, f, _ -> f
                   then ((match v_w with _, f, _ -> f), v_w) :: []
                   else [])
                 !s_windows)))
    end
    else
      begin if (match v_q with _, _, _, f, _, _, _ -> f) = "fetch" then begin
        emit
          (List.concat_map
             (fun v_p -> (match v_p with _, f -> f) :: [])
             (List.stable_sort
                (fun (a0, a1) (b0, b1) ->
                  match Int.compare a0 b0 with
                  | 0 ->
                      (fun (a0, a1, a2) (b0, b1, b2) ->
                        match String.compare a0 b0 with
                        | 0 -> ( match Int.compare a1 b1 with 0 -> String.compare a2 b2 | c -> c)
                        | c -> c)
                        a1 b1
                  | c -> c)
                (List.concat_map
                   (fun v_w ->
                     if
                       ((not ((match v_w with _, f, _ -> f) < match v_q with f, _, _, _, _, _, _ -> f))
                       && (match v_w with _, f, _ -> f) < match v_q with _, _, _, _, _, f, _ -> f)
                       && (match v_w with f, _, _ -> f) = match v_q with _, f, _, _, _, _, _ -> f
                     then ((match v_w with _, f, _ -> f), v_w) :: []
                     else [])
                   !s_windows)))
      end
      else
        begin if (match v_q with _, _, _, f, _, _, _ -> f) = "expire" then begin
          s_windows :=
            List.concat_map
              (fun v_w ->
                if not ((match v_w with _, f, _ -> f) < match v_q with _, _, f, _, _, _, _ -> f) then
                  v_w :: []
                else [])
              !s_windows
        end
        else begin
          ()
        end
        end
      end
    end
