(* Kafka Streams' design (apache/kafka @ 995cfcf9): a sorted map of segments by window start time, each a
   sorted map of the records starting then (streams/.../state/internals/InMemoryWindowStore.java:78). A put
   adds to its segment (:221); a fetch of a key reads, in each segment in the range, the key's sub-range
   (:274), after one search finds whether the segment has the key, as the sub-map's iterator does (:1029); a
   fetch of all keys reads every record of the segments in the range (:398); expiry drops the segments before
   the oldest live time (:637). The original keeps duplicates apart by a sequence number in the key, so that
   they come back in the order put; here they are counted, and records of a key come back in order of value,
   as the program answers. *)

open Generated.Window_store_source
module T = Map.Make (Int)

module R = Map.Make (struct
  type t = string * string (* key, value *)

  let compare (k, v) (k', v') = match String.compare k k' with 0 -> String.compare v v' | c -> c
end)

type state = { mutable segments : int R.t T.t }

let init () = { segments = T.empty }
let in_range s from until = Seq.take_while (fun (t, _) -> t < until) (T.to_seq_from from s.segments)

let records start seg acc =
  Seq.fold_left (fun acc ((k, v), n) -> List.init n (fun _ -> (k, start, v)) @ acc) acc seg

let step s ((from, key, min_live, op, start, until, value) : query) (emit : answer -> unit) =
  match op with
  | "put" ->
      let seg = Option.value ~default:R.empty (T.find_opt start s.segments) in
      s.segments <-
        T.add start
          (R.update (key, value) (function None -> Some 1 | Some n -> Some (n + 1)) seg)
          s.segments
  | "fetch_all" ->
      emit
        (List.rev
           (Seq.fold_left (fun acc (t, seg) -> records t (R.to_seq seg) acc) [] (in_range s from until)))
  | "fetch" ->
      let of_key seg =
        match R.find_first_opt (fun (k, _) -> String.compare k key >= 0) seg with
        | Some ((k, _), _) when k = key ->
            Seq.take_while (fun ((k, _), _) -> k = key) (R.to_seq_from (key, "") seg)
        | _ -> Seq.empty
      in
      emit
        (List.rev (Seq.fold_left (fun acc (t, seg) -> records t (of_key seg) acc) [] (in_range s from until)))
  | "expire" ->
      let _, at, later = T.split min_live s.segments in
      s.segments <- (match at with Some seg -> T.add min_live seg later | None -> later)
  | _ -> ()
