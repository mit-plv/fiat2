(* Mixes at a given read share: r% of the operations are reads and the rest writes. Within the reads, and
   within the writes, each kind keeps its mean share of the two scenario mixes, so that across read shares
   only the split between reads and writes changes. Each kind is given as its weights in the read-heavy and
   the write-heavy mix; the result is the kinds' weights at read share r, out of 10,000. *)

let shares (kinds : (int * int) list) =
  let share sel =
    let t = List.fold_left (fun s k -> s + sel k) 0 kinds in
    fun k -> float (sel k) /. float t
  in
  let rh = share fst and wh = share snd in
  List.map (fun k -> (rh k +. wh k) /. 2.) kinds

let weights r ~reads ~writes =
  if r < 0 || r > 100 then invalid_arg "read share";
  let scale p = List.map (fun s -> int_of_float (Float.round (float p *. 100. *. s))) in
  (scale r (shares reads), scale (100 - r) (shares writes))
