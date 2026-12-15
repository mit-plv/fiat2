(* Jenkins' design (jenkinsci/jenkins @ 81dc9a3e): the users in a map by id, added only if their id is free
   (core/src/main/java/hudson/model/User.java:1106, :1198). A suggestion scans all users in id order for the
   display names containing the token (hudson/search/CollectionSearchIndex.java:64); a find takes the user
   with the token as id, or else scans them in id order for the first with the token as full name
   (User.java:1294). Both scan User.getAll, which copies the users out of a hash map and sorts them by id
   (User.java:693); the map here is ordered by id and immutable, so the scans walk it directly. The original
   compares names ignoring case unless configured not to; here case counts, as the program has it. *)

open Generated.User_search_source
module M = Map.Make (String)

type state = { mutable users : string M.t }

let init () = { users = M.empty }

let step s ((id, name, op, token) : query) (emit : answer -> unit) =
  match op with
  | "add" -> if not (M.mem id s.users) then s.users <- M.add id name s.users
  | "remove" -> s.users <- M.remove id s.users
  | "find" ->
      let row =
        match M.find_opt token s.users with
        | Some n -> Some (token, n)
        | None -> (
            let exception Found of string * string in
            match M.iter (fun id n -> if n = token then raise_notrace (Found (id, n))) s.users with
            | () -> None
            | exception Found (id, n) -> Some (id, n))
      in
      emit (row, S0.empty)
  | "suggest" ->
      emit
        ( None,
          M.fold
            (fun id n found -> if Rt.contains n token then S0.add (id, n) found else found)
            s.users S0.empty )
  | _ -> ()
