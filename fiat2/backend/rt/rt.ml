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

let range lo hi = List.init (max 0 (hi - lo)) (fun i -> lo + i)
