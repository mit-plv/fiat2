(* Keycloak's design (keycloak/keycloak @ dd4ae31d): the database holds the rows by primary key; reads go to a
   cache of two maps, by id and by alias, built from the rows in one pass (CachedRealm.java:301); every write
   goes to the database and invalidates the cache, even if it then fails, and the next read rebuilds it. The
   alias check scans the rows up to the first with the alias (jpa/RealmAdapter.java:1954, :2046), and so does
   the check this example adds to rename; Keycloak also sorts them first, which is omitted. A duplicate id
   violates the database's primary key, which Keycloak reports as a duplicate resource
   (EntityManagerProxy.java:250). *)

open Generated.Provider_registry_source
module M = Map.Make (String)

type row = string * string * string (* alias, id, name *)
type state = { mutable db : row M.t; mutable cache : (row M.t * row M.t) option }

let init () = { db = M.empty; cache = None }

let cached s =
  match s.cache with
  | Some c -> c
  | None ->
      let c =
        M.fold
          (fun _ ((alias, id, _) as r) (by_id, by_alias) -> (M.add id r by_id, M.add alias r by_alias))
          s.db (M.empty, M.empty)
      in
      s.cache <- Some c;
      c

let by_alias_scan s alias =
  let exception Found of row in
  match M.iter (fun _ ((a, _, _) as r) -> if a = alias then raise_notrace (Found r)) s.db with
  | () -> None
  | exception Found r -> Some r

let step s ((alias, id, name, op) : query) (emit : answer -> unit) =
  (* A write invalidates the cache before it is checked, as getDelegateForUpdate does *)
  if op = "add" || op = "rename" || op = "remove" then s.cache <- None;
  match op with
  | "add" ->
      if by_alias_scan s alias <> None then
        emit (Some "A Required Action Provider with given alias already exists.", None)
      else if M.mem id s.db then emit (Some "Duplicate resource error", None)
      else s.db <- M.add id (alias, id, name) s.db
  | "rename" -> (
      match (by_alias_scan s alias, M.find_opt id s.db) with
      | Some (_, other, _), _ when other <> id -> ()
      | _, Some (_, _, name) -> s.db <- M.add id (alias, id, name) s.db
      | _, None -> ())
  | "remove" -> if M.mem id s.db then s.db <- M.remove id s.db
  | "by_id" -> emit (None, M.find_opt id (fst (cached s)))
  | "by_alias" -> emit (None, M.find_opt alias (snd (cached s)))
  | _ -> ()
