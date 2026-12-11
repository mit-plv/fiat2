(* Random DelayingQueue workloads, shaped like a controller's retries: n items added first, waiting, then m
   operations drawn from a mix. A tick advances the clock by one; delays are uniform up to a bound that keeps
   about n items waiting at the rate the mix adds new ones, the first items having waited a while already. A
   fraction dup of adds names a waiting item again, as a controller requeues an object, and a fraction now
   of adds has no delay. *)

type query = Generated.Delaying_queue_source.query

(* Relative weights of the operations *)
type mix = { add : int; tick : int }

(* The waiting loop wakes often: a heartbeat, a timer *)
let read_heavy = { add = 50; tick = 50 }

(* A burst of failures being retried *)
let write_heavy = { add = 90; tick = 10 }

(* The mix at read share r (see Ratio): reads tick; writes add *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:[ (read_heavy.tick, write_heavy.tick) ]
      ~writes:[ (read_heavy.add, write_heavy.add) ]
  with
  | [ tick ], [ add ] -> { add; tick }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  dup : float;  (** the fraction of adds naming a waiting item *)
  now : float;  (** the fraction of adds with no delay *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; dup = 0.2; now = 0.05 }

module W = Set.Make (struct
  type t = int * string

  let compare = compare
end)

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let new_per_tick = (1. -. p.dup) *. (1. -. p.now) *. float (max 1 p.mix.add) /. float (max 1 p.mix.tick) in
  let max_delay = max 1 (int_of_float (2. *. float p.n /. new_per_tick)) in
  let a_delay () = 1 + Random.State.int rs max_delay in
  (* The waiting items as (id, ready time), by id, and by ready time *)
  let waiting = Pool.create fst in
  let due = ref W.empty in
  let clock = ref 0 and fresh = ref 0 in
  let item () =
    incr fresh;
    Printf.sprintf "default/obj-%d" !fresh
  in
  let add () =
    let data = match Pool.choose rs waiting with Some (d, _) when chance p.dup -> d | _ -> item () in
    let delay = if chance p.now then 0 else a_delay () in
    let ready = !clock + delay in
    (if delay >= 1 then
       match Pool.find waiting data with
       | Some (_, r) ->
           if ready < r then begin
             ignore (Pool.remove waiting data);
             Pool.add waiting (data, ready);
             due := W.add (ready, data) (W.remove (r, data) !due)
           end
       | None ->
           Pool.add waiting (data, ready);
           due := W.add (ready, data) !due);
    (data, delay, !clock, "add_after")
  in
  let tick () =
    incr clock;
    let ready, _, later = W.split (!clock + 1, "") !due in
    W.iter (fun (_, d) -> ignore (Pool.remove waiting d)) ready;
    due := later;
    ("", 0, !clock, "tick")
  in
  let ops = [ (p.mix.add, add); (p.mix.tick, tick) ] in
  let total = List.fold_left (fun s (w, _) -> s + w) 0 ops in
  let pick () =
    let rec go k = function
      | [ (_, f) ] -> f
      | (w, f) :: l -> if k < w then f else go (k - w) l
      | [] -> assert false
    in
    go (Random.State.int rs total) ops ()
  in
  let setup =
    List.init p.n (fun _ ->
        (* What is left of a delay, of which some has passed: the less the likelier *)
        let data = item () and delay = min (a_delay ()) (a_delay ()) in
        Pool.add waiting (data, delay);
        due := W.add (delay, data) !due;
        (data, delay, 0, "add_after"))
  in
  (setup, List.init p.m (fun _ -> pick ()))
