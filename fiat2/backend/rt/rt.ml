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

(* The three-character windows of a string, in order *)
let trigrams s = List.init (max 0 (String.length s - 2)) (fun i -> String.sub s i 3)

(* The maximal runs of characters not in seps *)
let words seps s =
  let n = String.length s in
  let rec go i start acc =
    if i = n then List.rev (if i > start then String.sub s start (i - start) :: acc else acc)
    else if String.contains seps s.[i] then go (i + 1) (i + 1) (if i > start then String.sub s start (i - start) :: acc else acc)
    else go (i + 1) start acc
  in
  go 0 0 []

(* Whether p occurs in s *)
let contains s p =
  let n = String.length s and k = String.length p in
  let rec at i = i + k <= n && (String.sub s i k = p || at (i + 1)) in
  at 0

(* A bag's element v counted n times, onto l *)
let rec repeat v n l = if n <= 0 then l else repeat v (n - 1) (v :: l)

(* The least of a list by cmp, or with sign -1 the greatest *)
let extreme cmp sign l =
  List.fold_left (fun m v -> match m with Some w when sign * cmp v w >= 0 -> m | _ -> Some v) None l

let range lo hi = List.init (max 0 (hi - lo)) (fun i -> lo + i)
