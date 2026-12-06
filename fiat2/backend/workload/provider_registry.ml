(* Random ProviderRegistry workloads: n providers added first, then m operations drawn from a mix. A model of
   the table lets operations name present keys, except for a fraction that miss. *)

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
  miss : float;  (** the fraction of reads, renames and removes naming an absent key *)
  dup : float;  (** the fraction of adds and renames taking another provider's alias *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; miss = 0.1; dup = 0.05 }

(* The present providers as (id, alias), in an array for uniform choice *)
type model = {
  mutable rows : (string * string) array;
  mutable size : int;
  pos : (string, int) Hashtbl.t;
  owner : (string, string) Hashtbl.t;  (** alias to id *)
}

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let st = { rows = Array.make 16 ("", ""); size = 0; pos = Hashtbl.create 16; owner = Hashtbl.create 16 } in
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
  let add_row id alias =
    if st.size = Array.length st.rows then st.rows <- Array.append st.rows (Array.make st.size ("", ""));
    st.rows.(st.size) <- (id, alias);
    Hashtbl.replace st.pos id st.size;
    Hashtbl.replace st.owner alias id;
    st.size <- st.size + 1
  in
  let remove_row id =
    match Hashtbl.find_opt st.pos id with
    | None -> ()
    | Some i ->
        let _, alias = st.rows.(i) in
        let last = st.rows.(st.size - 1) in
        st.rows.(i) <- last;
        Hashtbl.replace st.pos (fst last) i;
        Hashtbl.remove st.pos id;
        Hashtbl.remove st.owner alias;
        st.size <- st.size - 1
  in
  let some_row () = if st.size = 0 then None else Some st.rows.(Random.State.int rs st.size) in
  (* A present row, or with probability miss (or if none is present) fresh keys *)
  let target () =
    match some_row () with
    | Some r when Random.State.float rs 1. >= p.miss -> r
    | _ -> (new_id (), new_alias ())
  in
  let taken () = if Random.State.float rs 1. < p.dup then Option.map snd (some_row ()) else None in
  let add () =
    let id = new_id () in
    match taken () with
    | Some alias -> (alias, id, "Duplicate", "add")
    | None ->
        let alias = new_alias () in
        add_row id alias;
        (alias, id, "Action " ^ alias, "add")
  in
  let rename () =
    let id, _ = target () in
    let alias = match taken () with Some a -> a | None -> new_alias () in
    (match Hashtbl.find_opt st.owner alias with
    | Some other when other <> id -> ()
    | _ ->
        if Hashtbl.mem st.pos id then begin
          remove_row id;
          add_row id alias
        end);
    (alias, id, "", "rename")
  in
  let remove () =
    let id, _ = target () in
    remove_row id;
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
        let id = new_id () and alias = new_alias () in
        add_row id alias;
        (alias, id, "Action " ^ alias, "add"))
  in
  (setup, List.init p.m (fun _ -> pick ()))
