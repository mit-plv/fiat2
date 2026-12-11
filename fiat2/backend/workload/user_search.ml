(* Random UserSearch workloads, shaped like Jenkins' search box: n users added first, then m operations drawn
   from a mix. Full names are a first and a last name from lists of names, so some are shared, and ids are
   built from them. A suggestion is for a fragment of a user's name of one to six characters, as typed; a
   find is for an id, a full name or, with probability miss, neither. A fraction dup of adds reuses an id. *)

type query = Generated.User_search_source.query

(* Relative weights of the operations. Adds and removes are balanced, counting misses, to keep the table at n. *)
type mix = { suggest : int; find : int; add : int; remove : int }

(* Users typing in the search box *)
let read_heavy = { suggest = 700; find = 250; add = 24; remove = 26 }

(* Accounts being created and deleted, as from a directory sync *)
let write_heavy = { suggest = 300; find = 100; add = 284; remove = 316 }

(* The mix at read share r (see Ratio): reads suggest, find; writes add, remove *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:[ (read_heavy.suggest, write_heavy.suggest); (read_heavy.find, write_heavy.find) ]
      ~writes:[ (read_heavy.add, write_heavy.add); (read_heavy.remove, write_heavy.remove) ]
  with
  | [ suggest; find ], [ add; remove ] -> { suggest; find; add; remove }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  firsts : int;  (** the number of first names *)
  lasts : int;  (** the number of last names *)
  miss : float;  (** the fraction of finds and removes naming no user *)
  dup : float;  (** the fraction of adds reusing a present id *)
}

let default =
  { seed = 0; n = 1000; m = 10000; mix = read_heavy; firsts = 300; lasts = 1000; miss = 0.1; dup = 0. }

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let name () =
    let s =
      String.init (3 + Random.State.int rs 5) (fun _ -> Char.chr (Char.code 'a' + Random.State.int rs 26))
    in
    String.capitalize_ascii s
  in
  let firsts = Array.init (max 1 p.firsts) (fun _ -> name ())
  and lasts = Array.init (max 1 p.lasts) (fun _ -> name ()) in
  let pick a = a.(Random.State.int rs (Array.length a)) in
  (* The present users as (id, name), by id, and the ones once present *)
  let live = Pool.create fst and gone = Pool.create fst in
  let fresh = ref 0 in
  let q ?(id = "") ?(name = "") ?(token = "") op : query = (id, name, op, token) in
  let new_user () =
    incr fresh;
    let f = pick firsts and l = pick lasts in
    (Printf.sprintf "%s.%s%d" (String.lowercase_ascii f) (String.lowercase_ascii l) !fresh, f ^ " " ^ l)
  in
  let add () =
    let id, name =
      match Pool.choose rs live with
      | Some (i, _) when chance p.dup -> (i, snd (new_user ()))
      | _ -> new_user ()
    in
    if not (Pool.mem live id) then Pool.add live (id, name);
    q ~id ~name "add"
  in
  let remove () =
    let id =
      match Pool.choose rs live with
      | Some (i, _) when not (chance p.miss) -> i
      | _ -> ( match Pool.choose rs gone with Some (i, _) -> i | None -> fst (new_user ()))
    in
    Option.iter (Pool.add gone) (Pool.remove live id);
    q ~id "remove"
  in
  let suggest () =
    let token =
      match Pool.choose rs live with
      | Some (_, n) ->
          let k = min (String.length n) (1 + Random.State.int rs 6) in
          String.sub n (Random.State.int rs (String.length n - k + 1)) k
      | None -> name ()
    in
    q ~token "suggest"
  in
  let find () =
    let token =
      match Pool.choose rs live with
      | Some (i, n) when not (chance p.miss) -> if chance 0.5 then i else n
      | _ -> name ()
    in
    q ~token "find"
  in
  let ops = [ (p.mix.suggest, suggest); (p.mix.find, find); (p.mix.add, add); (p.mix.remove, remove) ] in
  let total = List.fold_left (fun s (w, _) -> s + w) 0 ops in
  let pick_op () =
    let rec go k = function
      | [ (_, f) ] -> f
      | (w, f) :: l -> if k < w then f else go (k - w) l
      | [] -> assert false
    in
    go (Random.State.int rs total) ops ()
  in
  let setup =
    List.init p.n (fun _ ->
        let ((id, name) as u) = new_user () in
        Pool.add live u;
        q ~id ~name "add")
  in
  (setup, List.init p.m (fun _ -> pick_op ()))
