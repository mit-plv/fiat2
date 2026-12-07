(* Checks the runtime's range operations on dictionaries, which no example's workload runs in full: on random
   maps and bounds, absent and crossed ones too, against filtering the bindings by the semantics' range,
   lo <= k < hi *)

module M = Map.Make (Int)

let in_range lo hi k =
  Option.fold ~none:true ~some:(fun l -> l <= k) lo && Option.fold ~none:true ~some:(fun h -> k < h) hi

let () =
  let rs = Random.State.make [| 0 |] in
  let bound () = if Random.State.int rs 4 = 0 then None else Some (Random.State.int rs 51 - 25) in
  let ok = ref true in
  for _ = 1 to 10000 do
    let d =
      List.fold_left
        (fun d k -> M.add k (k * 7) d)
        M.empty
        (List.init (Random.State.int rs 30) (fun _ -> Random.State.int rs 41 - 20))
    in
    let lo = bound () and hi = bound () in
    let kept = List.filter (fun (k, _) -> in_range lo hi k) (M.bindings d) in
    let dropped = List.filter (fun (k, _) -> not (in_range lo hi k)) (M.bindings d) in
    if M.bindings (Rt.dict_range M.split M.add d lo hi) <> kept then ok := false;
    if M.bindings (Rt.dict_range_delete M.split M.add M.union M.empty d lo hi) <> dropped then ok := false
  done;
  Printf.printf "range and range delete (10000 maps): %s\n" (if !ok then "ok" else "MISMATCH");
  exit (if !ok then 0 else 1)
