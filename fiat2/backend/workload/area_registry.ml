(* Random AreaRegistry workloads: n areas created first, then m operations drawn from a mix. Areas lie on
   floors of about per_floor areas each, or on none. A model of the table lets operations name present keys
   and floors, except for a fraction that miss; half the misses name ones that were deleted, renamed away or
   removed, and so do some creates. Floors are only ever named, as in the original, which indexes no
   floorless areas. *)

type query = Generated.Area_registry_source.query

(* Relative weights of the operations. Creates and deletes are balanced, counting the ones that fail or miss, to
   keep the table at n, and so are floors added and removed. *)
type mix = {
  by_id : int;
  by_name : int;
  by_floor : int;
  create : int;
  update : int;
  delete : int;
  floor_removed : int;
}

(* Automations and voice commands read areas; users rarely change them *)
let read_heavy =
  { by_id = 400; by_name = 300; by_floor = 200; create = 32; update = 30; delete = 32; floor_removed = 6 }

let write_heavy =
  { by_id = 150; by_name = 150; by_floor = 100; create = 206; update = 150; delete = 209; floor_removed = 35 }

(* The mix at read share r (see Ratio): reads by_id, by_name, by_floor; writes create, update, delete, floor_removed *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:
        [
          (read_heavy.by_id, write_heavy.by_id);
          (read_heavy.by_name, write_heavy.by_name);
          (read_heavy.by_floor, write_heavy.by_floor);
        ]
      ~writes:
        [
          (read_heavy.create, write_heavy.create);
          (read_heavy.update, write_heavy.update);
          (read_heavy.delete, write_heavy.delete);
          (read_heavy.floor_removed, write_heavy.floor_removed);
        ]
  with
  | [ by_id; by_name; by_floor ], [ create; update; delete; floor_removed ] ->
      { by_id; by_name; by_floor; create; update; delete; floor_removed }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  per_floor : int;  (** the average number of areas on a floor *)
  miss : float;
      (** the fraction of operations naming an absent area or floor, and of creates reusing an old area *)
  dup : float;  (** the fraction of creates and updates taking another area's name *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; per_floor = 8; miss = 0.1; dup = 0.05 }

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let choose p = Pool.choose rs p in
  (* The present areas as (id, name, floor), by id, with each name's id and each floor's ids; the areas once
     present; and the floors present and removed *)
  let id (i, _, _) = i in
  let live = Pool.create id and gone = Pool.create id in
  let owner = Hashtbl.create 16 and members = Hashtbl.create 16 in
  let floors = Pool.create Fun.id and gone_floors = Pool.create Fun.id in
  let fresh = ref 0 in
  (* Shaped like the original's ids, slugs of the names *)
  let new_area () =
    incr fresh;
    (Printf.sprintf "area_%d" !fresh, Printf.sprintf "Area %d" !fresh)
  in
  let new_floor () =
    incr fresh;
    let f = Printf.sprintf "floor_%d" !fresh in
    Pool.add floors f;
    Hashtbl.replace members f (Hashtbl.create 16);
    f
  in
  (* A floor for a created or moved area: none for a tenth, else a present one or now and then a new one *)
  let floor_for () =
    if chance 0.1 then None
    else
      match choose floors with
      | Some f when not (chance (1. /. float p.per_floor)) -> Some f
      | _ -> Some (new_floor ())
  in
  let insert ((i, name, floor) as r) =
    Hashtbl.replace owner name i;
    Option.iter (fun f -> Hashtbl.replace (Hashtbl.find members f) i ()) floor;
    Pool.add live r
  in
  let delete i =
    match Pool.remove live i with
    | None -> ()
    | Some ((_, name, floor) as r) ->
        Hashtbl.remove owner name;
        Option.iter (fun f -> Hashtbl.remove (Hashtbl.find members f) i) floor;
        Pool.add gone r
  in
  (* A present area, or with probability miss (or if none is present) an old or a fresh one *)
  let target () =
    match choose live with
    | Some r when not (chance p.miss) -> r
    | _ -> (
        match choose gone with
        | Some r when chance 0.5 -> r
        | _ ->
            let i, name = new_area () in
            (i, name, None))
  in
  let target_floor () =
    match choose floors with
    | Some f when not (chance p.miss) -> f
    | _ -> (
        match choose gone_floors with
        | Some f when chance 0.5 -> f
        | _ ->
            incr fresh;
            Printf.sprintf "floor_%d" !fresh)
  in
  let taken () = if chance p.dup then Option.map (fun (_, name, _) -> name) (choose live) else None in
  (* As the program does: a create succeeds if neither key is present; an update if no other area has the name *)
  let create () =
    let ((i, name, floor) as r) =
      match (taken (), choose gone) with
      | Some name, _ -> (fst (new_area ()), name, floor_for ())
      | None, Some r when chance p.miss -> r
      | None, _ ->
          let i, name = new_area () in
          (i, name, floor_for ())
    in
    if not (Pool.mem live i || Hashtbl.mem owner name) then insert r;
    (floor, i, name, "create")
  in
  (* A rename or a move to another floor *)
  let update () =
    let i, old_name, old_floor = target () in
    let name, floor =
      match taken () with
      | Some name -> (name, old_floor)
      | None -> if chance 0.5 then (snd (new_area ()), old_floor) else (old_name, floor_for ())
    in
    (match Hashtbl.find_opt owner name with
    | Some other when other <> i -> ()
    | _ ->
        if Pool.mem live i then begin
          delete i;
          insert (i, name, floor)
        end);
    (floor, i, name, "update")
  in
  (* Recreated areas may lie on removed floors, so a removal clears whichever areas are on the floor *)
  let floor_removed () =
    let f = target_floor () in
    Option.iter
      (fun ids ->
        Hashtbl.iter
          (fun i () ->
            match Pool.find live i with
            | Some (_, name, _) ->
                delete i;
                insert (i, name, None)
            | None -> ())
          (Hashtbl.copy ids))
      (Hashtbl.find_opt members f);
    if Pool.mem floors f then begin
      ignore (Pool.remove floors f);
      Pool.add gone_floors f
    end;
    (Some f, "", "", "floor_removed")
  in
  let delete_op () =
    let i, _, _ = target () in
    delete i;
    (None, i, "", "delete")
  in
  let by_id () =
    let i, _, _ = target () in
    (None, i, "", "by_id")
  in
  let by_name () =
    let _, name, _ = target () in
    (None, "", name, "by_name")
  in
  let by_floor () = (Some (target_floor ()), "", "", "by_floor") in
  let ops =
    [
      (p.mix.by_id, by_id);
      (p.mix.by_name, by_name);
      (p.mix.by_floor, by_floor);
      (p.mix.create, create);
      (p.mix.update, update);
      (p.mix.delete, delete_op);
      (p.mix.floor_removed, floor_removed);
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
        let i, name = new_area () in
        let floor = floor_for () in
        insert (i, name, floor);
        (floor, i, name, "create"))
  in
  (setup, List.init p.m (fun _ -> pick ()))
