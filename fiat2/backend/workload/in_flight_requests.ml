(* Random InFlightRequests workloads, shaped like a Kafka client's network loop: n requests sent first, then m
   operations, reads and writes as often as a mix says. To keep about n requests in flight, a write sends one
   if fewer are, and else is a completion or a clearing, by the mix. Requests go to nodes of about per_node
   requests each, at most five, as the client sends only while a node can take more; the clock advances by one
   each operation, the timeout is several times a request's time in flight, and the first requests were sent
   over the timeout before the start, so that some time out as the operations go on; after each read of the
   nodes timed out, the client clears them, as it disconnects them (clients/.../NetworkClient.java:1009), each
   clearing in place of a later write. With probability miss a completion, a read of the last sent or a
   clearing names a node with none, and with probability dup a send reuses an id, in flight or completed,
   which the original's counter never does. *)

type query = Generated.In_flight_requests_source.query

(* Relative weights of the operations *)
type mix = {
  add : int;
  complete_next : int;
  complete_last_sent : int;
  last_sent : int;
  clear_all : int;
  count_node : int;
  count : int;
  can_send_more : int;
  timed_out : int;
}

(* An idle client polling: each poll checks for timeouts *)
let read_heavy =
  {
    add = 10;
    complete_next = 10;
    complete_last_sent = 2;
    last_sent = 5;
    clear_all = 3;
    count_node = 10;
    count = 10;
    can_send_more = 20;
    timed_out = 30;
  }

(* A busy producer: requests sent and answered *)
let write_heavy =
  {
    add = 30;
    complete_next = 30;
    complete_last_sent = 2;
    last_sent = 3;
    clear_all = 2;
    count_node = 3;
    count = 5;
    can_send_more = 15;
    timed_out = 10;
  }

(* The mix at read share r (see Ratio): reads last_sent, count_node, count, can_send_more, timed_out; writes add, complete_next, complete_last_sent, clear_all *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:
        [
          (read_heavy.last_sent, write_heavy.last_sent);
          (read_heavy.count_node, write_heavy.count_node);
          (read_heavy.count, write_heavy.count);
          (read_heavy.can_send_more, write_heavy.can_send_more);
          (read_heavy.timed_out, write_heavy.timed_out);
        ]
      ~writes:
        [
          (read_heavy.add, write_heavy.add);
          (read_heavy.complete_next, write_heavy.complete_next);
          (read_heavy.complete_last_sent, write_heavy.complete_last_sent);
          (read_heavy.clear_all, write_heavy.clear_all);
        ]
  with
  | ( [ last_sent; count_node; count; can_send_more; timed_out ],
      [ add; complete_next; complete_last_sent; clear_all ] ) ->
      {
        add;
        complete_next;
        complete_last_sent;
        last_sent;
        clear_all;
        count_node;
        count;
        can_send_more;
        timed_out;
      }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  per_node : int;  (** the average number of requests in flight to a node, at most five *)
  miss : float;  (** the fraction of completions, reads of the last sent and clearings at a node with none *)
  dup : float;  (** the fraction of sends reusing an id in flight *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; per_node = 3; miss = 0.05; dup = 0. }
let max_in_flight = 5

(* Requests as (deadline, id, node), in order of deadline *)
module D = Set.Make (struct
  type t = int * int * string

  let compare = compare
end)

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let per_node = max 1 (min max_in_flight p.per_node) in
  let nodes = Array.init (max 1 (p.n / per_node)) (Printf.sprintf "broker-%d") in
  let node () = nodes.(Random.State.int rs (Array.length nodes)) in
  let completing = p.mix.complete_next + p.mix.complete_last_sent + p.mix.clear_all in
  let total =
    p.mix.add + completing + p.mix.last_sent + p.mix.count_node + p.mix.count + p.mix.can_send_more
    + p.mix.timed_out
  in
  (* Several times a request's time in flight, so that timeouts are fewer than the writes can make up for *)
  let timeout = max 1 (4 * p.n * total / max 1 completing) in
  (* Each node's requests as (id, deadline), newest first; the nodes with some; the ids in flight, and done *)
  let queues = Hashtbl.create 16 and busy = Pool.create Fun.id and ids = Pool.create string_of_int in
  let done_ids = Pool.create string_of_int in
  let clock = ref 0 and fresh = ref 0 and deadlines = ref D.empty in
  let queue n = Option.value ~default:[] (Hashtbl.find_opt queues n) in
  let set n q =
    Hashtbl.replace queues n q;
    match q with [] -> ignore (Pool.remove busy n) | _ -> if not (Pool.mem busy n) then Pool.add busy n
  in
  let q ?(id = 0) ?(node = "") ?(timeout = 0) op : query = (id, node, !clock, op, timeout) in
  let send n =
    let id =
      match Pool.choose rs (if chance 0.5 then ids else done_ids) with
      | Some i when chance p.dup -> i
      | _ ->
          incr fresh;
          !fresh
    in
    if not (Pool.mem ids (string_of_int id)) then begin
      Pool.add ids id;
      set n ((id, !clock + timeout) :: queue n);
      deadlines := D.add (!clock + timeout, id, n) !deadlines
    end;
    q ~id ~node:n ~timeout "add"
  in
  (* A node with requests, or with probability miss (or if none has any) one perhaps with none *)
  let some_node () = match Pool.choose rs busy with Some n when not (chance p.miss) -> n | _ -> node () in
  let drop n i =
    ignore (Pool.remove ids (string_of_int i));
    Pool.add done_ids i;
    List.iter (fun (j, d) -> if j = i then deadlines := D.remove (d, j, n) !deadlines) (queue n);
    set n (List.filter (fun (j, _) -> j <> i) (queue n))
  in
  let rec add () =
    let n = node () in
    if List.length (queue n) < max_in_flight then send n else add ()
  in
  let complete_next () =
    let n = some_node () in
    (match List.rev (queue n) with (i, _) :: _ -> drop n i | [] -> ());
    [ q ~node:n "complete_next" ]
  in
  let complete_last_sent () =
    let n = some_node () in
    (match queue n with (i, _) :: _ -> drop n i | [] -> ());
    [ q ~node:n "complete_last_sent" ]
  in
  let clear n =
    List.iter
      (fun (i, d) ->
        ignore (Pool.remove ids (string_of_int i));
        Pool.add done_ids i;
        deadlines := D.remove (d, i, n) !deadlines)
      (queue n);
    set n [];
    q ~node:n "clear_all"
  in
  (* The client disconnects each node with a request timed out, which clears its requests *)
  let early_writes = ref 0 in
  let timed_out () =
    let late =
      List.of_seq
        (Seq.map (fun (_, _, n) -> n) (Seq.take_while (fun (d, _, _) -> d < !clock) (D.to_seq !deadlines)))
    in
    let clears = List.map clear (List.sort_uniq compare late) in
    early_writes := !early_writes + List.length clears;
    q "timed_out" :: clears
  in
  let at op () = [ q ~node:(some_node ()) op ] in
  let reads =
    [
      (p.mix.last_sent, at "last_sent");
      (p.mix.count_node, at "count_node");
      (p.mix.count, fun () -> [ q "count" ]);
      (p.mix.can_send_more, at "can_send_more");
      (p.mix.timed_out, timed_out);
    ]
  and completions =
    [
      (p.mix.complete_next, complete_next);
      (p.mix.complete_last_sent, complete_last_sent);
      (p.mix.clear_all, fun () -> [ clear (some_node ()) ]);
    ]
  in
  let draw ops =
    let rec go k = function
      | [ (_, f) ] -> f
      | (w, f) :: l -> if k < w then f else go (k - w) l
      | [] -> assert false
    in
    go (Random.State.int rs (List.fold_left (fun s (w, _) -> s + w) 0 ops)) ops ()
  in
  let rec pick () =
    if Random.State.int rs total >= p.mix.add + completing then draw reads
    else if !early_writes > 0 then begin
      decr early_writes;
      pick ()
    end
    else if Pool.size ids < max 1 p.n then [ add () ]
    else draw completions
  in
  let setup =
    List.init p.n (fun i ->
        clock := (i * timeout / max 1 p.n) - timeout;
        add ())
  in
  clock := 0;
  let rec ops_from k acc =
    if k >= p.m then List.rev acc
    else begin
      incr clock;
      let qs = pick () in
      ops_from (k + List.length qs) (List.rev_append qs acc)
    end
  in
  (setup, List.filteri (fun i _ -> i < p.m) (ops_from 0 []))
