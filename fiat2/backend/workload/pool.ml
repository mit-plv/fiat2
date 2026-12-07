(* Rows in an array, for uniform choice, with each key's position, for removal in constant time *)

type 'a t = { mutable rows : 'a array; mutable size : int; pos : (string, int) Hashtbl.t; key : 'a -> string }

let create key = { rows = [||]; size = 0; pos = Hashtbl.create 16; key }
let size p = p.size
let mem p k = Hashtbl.mem p.pos k
let find p k = Option.map (fun i -> p.rows.(i)) (Hashtbl.find_opt p.pos k)
let to_list p = List.init p.size (fun i -> p.rows.(i))
let choose rs p = if p.size = 0 then None else Some p.rows.(Random.State.int rs p.size)

let add p r =
  if p.size = Array.length p.rows then p.rows <- Array.append p.rows (Array.make (max 16 p.size) r);
  Hashtbl.replace p.pos (p.key r) p.size;
  p.rows.(p.size) <- r;
  p.size <- p.size + 1

(* Removes the row with the key, moving the last row into its place *)
let remove p k =
  match Hashtbl.find_opt p.pos k with
  | None -> None
  | Some i ->
      let r = p.rows.(i) and last = p.rows.(p.size - 1) in
      p.rows.(i) <- last;
      Hashtbl.replace p.pos (p.key last) i;
      Hashtbl.remove p.pos k;
      p.size <- p.size - 1;
      Some r
