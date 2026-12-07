(* Leaflet.markercluster's design (Leaflet/Leaflet.markercluster @ 541ecad): markers bucketed into square cells
   twice the radius wide, in a map of rows by cell y, each a map of cells by cell x, each cell a list of the
   markers and their points (src/DistanceGrid.js:8). Removing a marker scans its cell (:45), and a lookup scans
   the 2x2 cells the radius around the point overlaps, keeping the closest markers (:76). The group keeps each
   marker's point, by which it finds the marker's cell to remove it, adds a marker only if it lacks it, and
   moves a marker by removing and adding it (src/MarkerClusterGroup.js:276, :897, :943). The original keeps one
   closest marker; here all at the least distance, as the program answers. *)

open Generated.Marker_grid_source
module M = Map.Make (Int)

type row = int * int * int (* id, x, y *)
type state = { mutable points : (int * int) M.t; mutable rows : row list M.t M.t }

let radius = 80
let cell_size = 2 * radius
let init () = { points = M.empty; rows = M.empty }

(* Math.floor(x / cell_size) *)
let coord x = if x >= 0 then x / cell_size else -((-x + cell_size - 1) / cell_size)
let find k m d = Option.value ~default:d (M.find_opt k m)

let add_object s ((_, x, y) as r) =
  let cy = coord y and cx = coord x in
  let row = find cy s.rows M.empty in
  s.rows <- M.add cy (M.add cx (r :: find cx row []) row) s.rows

let remove_object s id (x, y) =
  let cy = coord y and cx = coord x in
  let row = find cy s.rows M.empty in
  match List.filter (fun (i, _, _) -> i <> id) (find cx row []) with
  | [] ->
      let row = M.remove cx row in
      s.rows <- (if M.is_empty row then M.remove cy s.rows else M.add cy row s.rows)
  | cell -> s.rows <- M.add cy (M.add cx cell row) s.rows

let near_objects s px py =
  let x = coord (px - radius) and y = coord (py - radius) in
  let best = ref (radius * radius) and closest = ref [] in
  for dy = 0 to 1 do
    let row = find (y + dy) s.rows M.empty in
    for dx = 0 to 1 do
      List.iter
        (fun ((_, mx, my) as r) ->
          let d = ((mx - px) * (mx - px)) + ((my - py) * (my - py)) in
          if d < !best then begin
            best := d;
            closest := [ r ]
          end
          else if d = !best then closest := r :: !closest)
        (find (x + dx) row [])
    done
  done;
  !closest

let step s ((id, op, x, y) : query) (emit : answer -> unit) =
  match op with
  | "add" ->
      if not (M.mem id s.points) then begin
        s.points <- M.add id (x, y) s.points;
        add_object s (id, x, y)
      end
  | "remove" ->
      Option.iter
        (fun p ->
          remove_object s id p;
          s.points <- M.remove id s.points)
        (M.find_opt id s.points)
  | "move" ->
      Option.iter
        (fun p ->
          remove_object s id p;
          s.points <- M.add id (x, y) s.points;
          add_object s (id, x, y))
        (M.find_opt id s.points)
  | "near" ->
      let incr = function None -> Some 1 | Some n -> Some (n + 1) in
      emit (List.fold_left (fun b r -> M0.update r incr b) M0.empty (near_objects s x y))
  | _ -> ()
