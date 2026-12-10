(* Random WindowStore workloads, shaped like the window store of a stream-stream join: n records put first, then
   m operations drawn from a mix. Stream time advances by one about every per_start puts, a record starts at
   stream time or a little before, as records arrive out of order, and the retention period keeps about n
   records live; an expiry drops the windows older than it. A join reads one key's records within a join
   window around stream time; a fetch of all keys reads a short range. A fraction dup of puts repeats a recent
   record, which the store keeps. *)

type query = Generated.Window_store_source.query

(* Relative weights of the operations *)
type mix = { put : int; fetch : int; fetch_all : int; expire : int }

(* Interactive queries and joins reading a slow stream *)
let read_heavy = { put = 20; fetch = 70; fetch_all = 5; expire = 5 }

(* A join: each record is put and its key's records in the other stream's window read *)
let write_heavy = { put = 45; fetch = 45; fetch_all = 1; expire = 9 }

(* The mix at read share r (see Ratio): reads fetch, fetch_all; writes put, expire *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:[ (read_heavy.fetch, write_heavy.fetch); (read_heavy.fetch_all, write_heavy.fetch_all) ]
      ~writes:[ (read_heavy.put, write_heavy.put); (read_heavy.expire, write_heavy.expire) ]
  with
  | [ fetch; fetch_all ], [ put; expire ] -> { put; fetch; fetch_all; expire }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  per_start : int;  (** the average number of records starting at a time *)
  per_key : int;  (** the average number of live records of a key *)
  dup : float;  (** the fraction of puts repeating a recent record *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = write_heavy; per_start = 4; per_key = 10; dup = 0.05 }

let q ?(from = 0) ?(key = "") ?(min_live = 0) ?(start = 0) ?(until = 0) ?(value = "") op : query =
  (from, key, min_live, op, start, until, value)

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let retention = max 1 (p.n / p.per_start) in
  let keys = max 1 (p.n / p.per_key) in
  let join_window = max 1 (retention / 10) in
  let now = ref 0 and last = ref None in
  let key () = Printf.sprintf "key-%d" (Random.State.int rs keys) in
  let put () =
    if chance (1. /. float p.per_start) then incr now;
    let r =
      match !last with
      | Some r when chance p.dup -> r
      | _ ->
          ( key (),
            !now - Random.State.int rs (max 1 (join_window / 4)),
            Printf.sprintf "v%d" (Random.State.int rs 1000) )
    in
    last := Some r;
    let key, start, value = r in
    q ~key ~start ~value "put"
  in
  let fetch () = q ~key:(key ()) ~from:(!now - join_window) ~until:(!now + join_window + 1) "fetch" in
  let fetch_all () =
    let from = !now - Random.State.int rs retention in
    q ~from ~until:(from + max 1 (join_window / 10)) "fetch_all"
  in
  let expire () = q ~min_live:(!now - retention + 1) "expire" in
  let ops =
    [ (p.mix.put, put); (p.mix.fetch, fetch); (p.mix.fetch_all, fetch_all); (p.mix.expire, expire) ]
  in
  let total = List.fold_left (fun s (w, _) -> s + w) 0 ops in
  let pick () =
    let rec go k = function
      | [ (_, f) ] -> f
      | (w, f) :: l -> if k < w then f else go (k - w) l
      | [] -> assert false
    in
    go (Random.State.int rs total) ops ()
  in
  let setup = List.init p.n (fun _ -> put ()) in
  (setup, List.init p.m (fun _ -> pick ()))
