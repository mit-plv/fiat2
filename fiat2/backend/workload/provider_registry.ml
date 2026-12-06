(* Random ProviderRegistry workloads: n providers added first, then m operations drawn from a mix. A model of
   the table lets operations name present keys, except for a fraction that miss; half the misses name keys
   that were removed or renamed away, and so do some adds, so that stale index entries would show. *)

type query = Generated.Provider_registry_source.query

(* Relative weights of the operations *)
type mix = { by_id : int; by_alias : int; add : int; rename : int; remove : int }

(* Logins read providers; admins rarely change them *)
let read_heavy = { by_id = 45; by_alias = 45; add = 4; rename = 2; remove = 4 }
let write_heavy = { by_id = 20; by_alias = 20; add = 25; rename = 10; remove = 25 }

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  miss : float;
      (** the fraction of reads, renames and removes naming an absent key, and of adds reusing old keys *)
  dup : float;  (** the fraction of adds and renames taking another provider's alias *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; miss = 0.1; dup = 0.05 }

(* Rows as (id, alias) in arrays, for uniform choice *)
type pool = { mutable rows : (string * string) array; mutable size : int }

let push p r =
  if p.size = Array.length p.rows then p.rows <- Array.append p.rows (Array.make (max 16 p.size) ("", ""));
  p.rows.(p.size) <- r;
  p.size <- p.size + 1

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let choose q = if q.size = 0 then None else Some q.rows.(Random.State.int rs q.size) in
  (* The present rows, with each id's position in them and each alias's id; and the rows once present *)
  let live = { rows = [||]; size = 0 } and gone = { rows = [||]; size = 0 } in
  let pos = Hashtbl.create 16 and owner = Hashtbl.create 16 in
  let fresh = ref 0 in
  (* Shaped like Keycloak's UUID ids, unique by the counter in the last group *)
  let new_id () =
    incr fresh;
    let r () = Random.State.bits rs in
    Printf.sprintf "%08x-%04x-4%03x-%04x-%012x"
      (r () land 0xffffffff)
      (r () land 0xffff)
      (r () land 0xfff)
      (r () land 0xffff)
      !fresh
  in
  let new_alias () =
    incr fresh;
    Printf.sprintf "ACTION_%d" !fresh
  in
  let insert (id, alias) =
    Hashtbl.replace pos id live.size;
    Hashtbl.replace owner alias id;
    push live (id, alias)
  in
  let delete id =
    match Hashtbl.find_opt pos id with
    | None -> ()
    | Some i ->
        let ((_, alias) as r) = live.rows.(i) and last = live.rows.(live.size - 1) in
        live.rows.(i) <- last;
        Hashtbl.replace pos (fst last) i;
        Hashtbl.remove pos id;
        Hashtbl.remove owner alias;
        live.size <- live.size - 1;
        push gone r
  in
  (* A present row, or with probability miss (or if none is present) an old or a fresh one *)
  let target () =
    match choose live with
    | Some r when not (chance p.miss) -> r
    | _ -> ( match choose gone with Some r when chance 0.5 -> r | _ -> (new_id (), new_alias ()))
  in
  let taken () = if chance p.dup then Option.map snd (choose live) else None in
  (* As the program does: an add succeeds if neither key is present; a rename if no other row has the alias *)
  let add () =
    let id, alias =
      match (taken (), choose gone) with
      | Some a, _ -> (new_id (), a)
      | None, Some r when chance p.miss -> r
      | None, _ -> (new_id (), new_alias ())
    in
    if not (Hashtbl.mem pos id || Hashtbl.mem owner alias) then insert (id, alias);
    (alias, id, "Action " ^ alias, "add")
  in
  let rename () =
    let id, _ = target () in
    let alias = match taken () with Some a -> a | None -> new_alias () in
    (match Hashtbl.find_opt owner alias with
    | Some other when other <> id -> ()
    | _ ->
        if Hashtbl.mem pos id then begin
          delete id;
          insert (id, alias)
        end);
    (alias, id, "", "rename")
  in
  let remove () =
    let id, _ = target () in
    delete id;
    ("", id, "", "remove")
  in
  let by_id () = ("", fst (target ()), "", "by_id") in
  let by_alias () = (snd (target ()), "", "", "by_alias") in
  let ops =
    [
      (p.mix.by_id, by_id);
      (p.mix.by_alias, by_alias);
      (p.mix.add, add);
      (p.mix.rename, rename);
      (p.mix.remove, remove);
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
        let ((id, alias) as r) = (new_id (), new_alias ()) in
        insert r;
        (alias, id, "Action " ^ alias, "add"))
  in
  (setup, List.init p.m (fun _ -> pick ()))
