(* Random InformerCache workloads: n objects added first, then m operations drawn from a mix. Objects lie in
   namespaces of about per_ns objects each, and keys are namespace/name, as in Kubernetes. An update replaces a
   present object's version, or a third of the time adds an object; with probability miss, reads and deletes
   name absent keys and namespaces, half of the keys deleted ones, and so do some adds, as a StatefulSet
   recreates its pods. A fraction moves of updates moves an object to another namespace, which Kubernetes
   never does, but which the program allows. *)

type query = Generated.Informer_cache_source.query

(* Relative weights of the operations *)
type mix = { get : int; by_namespace : int; count : int; update : int; delete : int }

(* Controllers read objects; pods change status now and then *)
let read_heavy = { get = 50; by_namespace = 15; count = 15; update = 15; delete = 5 }

(* Churn, as when jobs start and finish: adds about as many as deletes *)
let write_heavy = { get = 15; by_namespace = 5; count = 5; update = 60; delete = 20 }

(* The mix at read share r (see Ratio): reads get, by_namespace, count; writes update, delete *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:
        [
          (read_heavy.get, write_heavy.get);
          (read_heavy.by_namespace, write_heavy.by_namespace);
          (read_heavy.count, write_heavy.count);
        ]
      ~writes:[ (read_heavy.update, write_heavy.update); (read_heavy.delete, write_heavy.delete) ]
  with
  | [ get; by_namespace; count ], [ update; delete ] -> { get; by_namespace; count; update; delete }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  per_ns : int;  (** the average number of objects in a namespace *)
  miss : float;
      (** the fraction of operations naming an absent key or namespace, and of adds reusing old keys *)
  moves : float;  (** the fraction of updates moving an object to another namespace *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; per_ns = 50; miss = 0.1; moves = 0. }

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let choose q = Pool.choose rs q in
  let namespaces = Array.init (max 1 (p.n / p.per_ns)) (Printf.sprintf "ns-%d") in
  let namespace () = namespaces.(Random.State.int rs (Array.length namespaces)) in
  (* The present objects as (key, namespace), by key, and the objects once present *)
  let live = Pool.create fst and gone = Pool.create fst in
  let fresh = ref 0 in
  let next () =
    incr fresh;
    !fresh
  in
  let new_key () =
    let ns = namespace () in
    (Printf.sprintf "%s/pod-%d" ns (next ()), ns)
  in
  let version () = Printf.sprintf "rv-%d" (next ()) in
  let delete key = Option.iter (Pool.add gone) (Pool.remove live key) in
  (* A present object, or with probability miss (or if none is present) an old or a fresh one *)
  let target () =
    match choose live with
    | Some r when not (chance p.miss) -> r
    | _ -> ( match choose gone with Some r when chance 0.5 -> r | _ -> new_key ())
  in
  let target_ns () = if chance p.miss then Printf.sprintf "ns-absent-%d" (next ()) else namespace () in
  let update () =
    let key, ns =
      match choose live with
      | Some (key, ns) when chance (2. /. 3.) -> (key, if chance p.moves then namespace () else ns)
      | _ -> ( match choose gone with Some r when chance p.miss -> r | _ -> new_key ())
    in
    ignore (Pool.remove live key);
    Pool.add live (key, ns);
    (key, ns, version (), "update")
  in
  let delete_op () =
    let key, _ = target () in
    delete key;
    (key, "", "", "delete")
  in
  let get () = (fst (target ()), "", "", "get") in
  let by_namespace () = ("", target_ns (), "", "by_namespace") in
  let count () = ("", target_ns (), "", "count") in
  let ops =
    [
      (p.mix.get, get);
      (p.mix.by_namespace, by_namespace);
      (p.mix.count, count);
      (p.mix.update, update);
      (p.mix.delete, delete_op);
    ]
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
  let setup =
    List.init p.n (fun _ ->
        let ((key, ns) as r) = new_key () in
        Pool.add live r;
        (key, ns, version (), "update"))
  in
  (setup, List.init p.m (fun _ -> pick ()))
