(* Random MarkerGrid workloads: n markers added first, then m operations drawn from a mix. Markers lie uniformly
   in a square around the origin, so that cells, twice the radius wide, hold about per_cell markers each; a
   lookup asks for a point in the square, half the time a marker's own. A model of the table lets removes and
   moves name present markers, except for a fraction that miss, half of them removed ones, and lets some adds
   repeat a present id or reuse an old one. *)

type query = Generated.Marker_grid_source.query

(* Relative weights of the operations *)
type mix = { near : int; add : int; remove : int; move : int }

(* Clustering a map's markers: lookups, with markers added and removed as data loads *)
let read_heavy = { near = 70; add = 10; remove = 10; move = 10 }

(* Tracking: markers come and go and move *)
let write_heavy = { near = 20; add = 30; remove = 30; move = 20 }

(* The mix at read share r (see Ratio): reads near; writes add, remove, move *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:[ (read_heavy.near, write_heavy.near) ]
      ~writes:
        [
          (read_heavy.add, write_heavy.add);
          (read_heavy.remove, write_heavy.remove);
          (read_heavy.move, write_heavy.move);
        ]
  with
  | [ near ], [ add; remove; move ] -> { near; add; remove; move }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  per_cell : int;  (** the average number of markers in a cell at the start *)
  miss : float;  (** the fraction of removes and moves naming an absent marker, and of adds reusing old ids *)
  dup : float;  (** the fraction of adds repeating a present id *)
}

let default = { seed = 0; n = 1000; m = 10000; mix = read_heavy; per_cell = 10; miss = 0.1; dup = 0.05 }
let radius = 80

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let choose q = Pool.choose rs q in
  let cell = 2 * radius in
  let half = max 1 (int_of_float (sqrt (float p.n /. float p.per_cell)) * cell / 2) in
  let coord () = Random.State.int rs (2 * half) - half in
  (* The present markers as (id, x, y), by id, and the markers once present *)
  let key (id, _, _) = string_of_int id in
  let live = Pool.create key and gone = Pool.create key in
  let fresh = ref 0 in
  let new_id () =
    incr fresh;
    !fresh
  in
  let delete id = Option.iter (Pool.add gone) (Pool.remove live (string_of_int id)) in
  (* A present marker, or with probability miss (or if none is present) an old or a fresh one *)
  let target () =
    match choose live with
    | Some r when not (chance p.miss) -> r
    | _ -> ( match choose gone with Some r when chance 0.5 -> r | _ -> (new_id (), coord (), coord ()))
  in
  (* As the program does: an add succeeds if the id is absent *)
  let add () =
    let ((id, x, y) as r) =
      match (choose live, choose gone) with
      | Some (id, _, _), _ when chance p.dup -> (id, coord (), coord ())
      | _, Some r when chance p.miss -> r
      | _ -> (new_id (), coord (), coord ())
    in
    if not (Pool.mem live (key r)) then Pool.add live r;
    (id, "add", x, y)
  in
  let remove () =
    let id, _, _ = target () in
    delete id;
    (id, "remove", 0, 0)
  in
  (* A move within the radius of the marker's point *)
  let move () =
    let id, x, y = target () in
    let step () = Random.State.int rs ((2 * radius) + 1) - radius in
    let x = x + step () and y = y + step () in
    if Pool.mem live (string_of_int id) then begin
      ignore (Pool.remove live (string_of_int id));
      Pool.add live (id, x, y)
    end;
    (id, "move", x, y)
  in
  let near () =
    match choose live with
    | Some (_, x, y) when chance 0.5 -> (0, "near", x, y)
    | _ -> (0, "near", coord (), coord ())
  in
  let ops = [ (p.mix.near, near); (p.mix.add, add); (p.mix.remove, remove); (p.mix.move, move) ] in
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
        let ((id, x, y) as r) = (new_id (), coord (), coord ()) in
        Pool.add live r;
        (id, "add", x, y))
  in
  (setup, List.init p.m (fun _ -> pick ()))
