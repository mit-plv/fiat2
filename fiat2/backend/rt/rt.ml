let cmp_option c a b =
  match a, b with
  | None, None -> 0
  | None, Some _ -> -1
  | Some _, None -> 1
  | Some a, Some b -> c a b

let rec cmp_list c a b =
  match a, b with
  | [], [] -> 0
  | [], _ -> -1
  | _, [] -> 1
  | x :: a, y :: b -> (match c x y with 0 -> cmp_list c a b | n -> n)

(* Counts of a bag's element *)
let incr = function None -> Some 1 | Some n -> Some (n + 1)

(* A bag's count of an element less k: the difference of bags, element by element of the second *)
let decr k = function Some n when n > k -> Some (n - k) | _ -> None

(* Z.div and Z.modulo: rounded towards negative infinity, with x / 0 = 0 and x mod 0 = x *)
let div a b =
  if b = 0 then 0 else
    let q = a / b in if a mod b <> 0 && (a < 0) <> (b < 0) then q - 1 else q

let modulo a b =
  if b = 0 then a else
    let r = a mod b in if r <> 0 && (r < 0) <> (b < 0) then r + b else r

(* The entries of a map with keys in [lo, hi), either bound absent meaning none, by splitting it; and the others *)
let dict_range split add d lo hi =
  let d = match lo with None -> d | Some l -> let _, v, r = split l d in (match v with None -> r | Some x -> add l x r) in
  match hi with None -> d | Some h -> let l, _, _ = split h d in l

let dict_range_delete split add union empty d lo hi =
  let below = match lo with None -> empty | Some l -> let l, _, _ = split l d in l in
  let above = match hi with None -> empty | Some h -> let _, v, r = split h d in (match v with None -> r | Some x -> add h x r) in
  union (fun _ x _ -> Some x) below above

let range lo hi = List.init (max 0 (hi - lo)) (fun i -> lo + i)
