(* client-go's design (kubernetes/client-go @ 96596e7a): the waiting entries in a binary heap ordered by ready
   time, with a map from each item to its entry, whose position in the heap the heap keeps up to date
   (util/workqueue/delaying_queue.go:307, :386). Adding a waiting item again with an earlier ready time moves
   its entry up the heap; each turn pops the entries whose time has come and peeks at the least ready time
   left. The heap is mutable, as the original's. The original takes entries of equal ready time out in heap
   order; here they are put in order of item, as the program answers. *)

open Generated.Delaying_queue_source
module M = Map.Make (String)

type entry = { data : string; mutable ready_at : int; mutable index : int }
type state = { mutable heap : entry array; mutable size : int; mutable entries : entry M.t }

let init () = { heap = [||]; size = 0; entries = M.empty }

let swap s i j =
  let a = s.heap.(i) and b = s.heap.(j) in
  s.heap.(i) <- b;
  s.heap.(j) <- a;
  b.index <- i;
  a.index <- j

let rec up s i =
  let p = (i - 1) / 2 in
  if i > 0 && s.heap.(i).ready_at < s.heap.(p).ready_at then begin
    swap s i p;
    up s p
  end

let rec down s i =
  let l = (2 * i) + 1 and r = (2 * i) + 2 in
  let m = if l < s.size && s.heap.(l).ready_at < s.heap.(i).ready_at then l else i in
  let m = if r < s.size && s.heap.(r).ready_at < s.heap.(m).ready_at then r else m in
  if m <> i then begin
    swap s i m;
    down s m
  end

let push s e =
  if s.size = Array.length s.heap then s.heap <- Array.append s.heap (Array.make (max 16 s.size) e);
  e.index <- s.size;
  s.heap.(s.size) <- e;
  s.size <- s.size + 1;
  up s e.index

let pop s =
  let e = s.heap.(0) in
  s.size <- s.size - 1;
  if s.size > 0 then begin
    s.heap.(0) <- s.heap.(s.size);
    s.heap.(0).index <- 0;
    down s 0
  end;
  e

let next s = if s.size = 0 then None else Some s.heap.(0).ready_at

let step s ((data, delay, now, op) : query) (emit : answer -> unit) =
  match op with
  | "add_after" -> (
      let ready_at = now + delay in
      if delay < 1 then emit (next s, [ (data, ready_at) ])
      else
        match M.find_opt data s.entries with
        | Some e ->
            if ready_at < e.ready_at then begin
              e.ready_at <- ready_at;
              up s e.index
            end
        | None ->
            let e = { data; ready_at; index = 0 } in
            push s e;
            s.entries <- M.add data e s.entries)
  | "tick" ->
      let rec ready acc =
        if s.size > 0 && s.heap.(0).ready_at <= now then begin
          let e = pop s in
          s.entries <- M.remove e.data s.entries;
          ready ((e.data, e.ready_at) :: acc)
        end
        else acc
      in
      let by_time (d, r) (d', r') = match Int.compare r r' with 0 -> String.compare d d' | c -> c in
      emit (next s, List.sort by_time (ready []))
  | _ -> ()
