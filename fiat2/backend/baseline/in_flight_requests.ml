(* Kafka's design (apache/kafka @ 995cfcf9): a map from each node to the deque of its requests, newest first,
   and the total kept by hand (clients/.../clients/InFlightRequests.java:34). A completion polls the node's
   oldest request, or its newest, failing at a node with none (:65, :84); clearing a node removes its deque and
   returns it oldest first (:144); the nodes with a request past its timeout are found by a scan of every
   request (:171), which is cheap at a client's scale, at most five requests per broker, and keeps no index
   up to date as the broker's throttling moves the deadlines (:182). The deques are lists, a node having at
   most five requests. The original checks nothing of the correlation ids, which its counter keeps apart;
   here the ids in flight are kept too, as the program declares them a key. Sending more is allowed below the
   maximum, without the original's check that the last send has completed. *)

open Generated.In_flight_requests_source
module M = Map.Make (String)
module I = Set.Make (Int)

type row = int * int * string (* deadline, id, node *)
type state = { mutable requests : row list M.t; mutable count : int; mutable ids : I.t }

let init () = { requests = M.empty; count = 0; ids = I.empty }

let answer ?(cleared = []) ?completed ?(count = 0) ?error ?last ?(nodes = S0.empty) ?(sendable = false) () :
    answer =
  (cleared, completed, count, error, last, nodes, sendable)

let queue s node = Option.value ~default:[] (M.find_opt node s.requests)
let none_for node = answer ~error:("There are no in-flight requests for node " ^ node) ()

let take s node ((_, id, _) as r) rest =
  s.requests <- M.add node rest s.requests;
  s.count <- s.count - 1;
  s.ids <- I.remove id s.ids;
  answer ~completed:r ()

let rec drop_last = function [] | [ _ ] -> [] | r :: l -> r :: drop_last l

let step s ((id, node, now, op, timeout) : query) (emit : answer -> unit) =
  match op with
  | "add" ->
      if not (I.mem id s.ids) then begin
        s.requests <- M.add node ((now + timeout, id, node) :: queue s node) s.requests;
        s.count <- s.count + 1;
        s.ids <- I.add id s.ids
      end
  | "complete_next" -> (
      match queue s node with
      | [] -> emit (none_for node)
      | q -> emit (take s node (List.nth q (List.length q - 1)) (drop_last q)))
  | "complete_last_sent" -> (
      match queue s node with [] -> emit (none_for node) | r :: rest -> emit (take s node r rest))
  | "last_sent" -> (
      match queue s node with [] -> emit (none_for node) | r :: _ -> emit (answer ~last:r ()))
  | "clear_all" ->
      let q = queue s node in
      s.requests <- M.remove node s.requests;
      s.count <- s.count - List.length q;
      List.iter (fun (_, i, _) -> s.ids <- I.remove i s.ids) q;
      emit (answer ~cleared:(List.rev q) ())
  | "count_node" -> emit (answer ~count:(List.length (queue s node)) ())
  | "count" -> emit (answer ~count:s.count ())
  | "can_send_more" -> emit (answer ~sendable:(List.length (queue s node) < 5) ())
  | "timed_out" ->
      emit
        (answer
           ~nodes:
             (M.fold
                (fun n q ns -> if List.exists (fun (d, _, _) -> d < now) q then S0.add n ns else ns)
                s.requests S0.empty)
           ())
  | _ -> ()
