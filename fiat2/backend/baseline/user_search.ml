(* Jenkins' design (jenkinsci/jenkins @ 81dc9a3e): the users in a map by id, added only if their id is free
   (core/src/main/java/hudson/model/User.java:1106). A suggestion scans all users, as a list of them copied
   and sorted by id, for the display names containing the token (hudson/search/CollectionSearchIndex.java:64,
   User.java:693); a find takes the user with the token as id, or else scans that list for the first with the
   token as full name (User.java:1294). The original compares names ignoring case unless configured not to;
   here case counts, as the program has it. *)

open Generated.User_search_source
module M = Map.Make (String)

type state = { mutable users : string M.t }

let init () = { users = M.empty }

(* User.getAll: a copy of the users, sorted by id *)
let all s =
  List.sort (fun (a, _) (b, _) -> String.compare a b) (M.fold (fun id name l -> (id, name) :: l) s.users [])

let step s ((id, name, op, token) : query) (emit : answer -> unit) =
  match op with
  | "add" -> if not (M.mem id s.users) then s.users <- M.add id name s.users
  | "remove" -> s.users <- M.remove id s.users
  | "find" ->
      let row =
        match M.find_opt token s.users with
        | Some n -> Some (token, n)
        | None -> List.find_opt (fun (_, n) -> n = token) (all s)
      in
      emit (row, S0.empty)
  | "suggest" ->
      emit
        ( None,
          List.fold_left
            (fun found ((_, n) as u) -> if Rt.contains n token then S0.add u found else found)
            S0.empty (all s) )
  | _ -> ()
