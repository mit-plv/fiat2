(* Home Assistant's design (home-assistant/core @ e751cd2b): areas in a dict by id, indexed by normalized
   name, to the area itself, and, for each floor, by the set of its areas' ids (helpers/area_registry.py:169,
   normalized_name_base_registry.py:45). Every write goes through __setitem__ or __delitem__ (registry.py:38,
   :61), which unindex the old entry, refusing a name in use by another area, and index the new one. Removing
   a floor updates each of its areas (area_registry.py:520). A read by floor builds a new list of the floor's
   areas from its ids, and its caller collects their ids into a new set (area_registry.py:211, target.py:264).
   Floorless areas are not indexed; the original never asks for them, and a read of them here scans. The
   program's names are taken as normalized already, so the name is the index's key. *)

open Generated.Area_registry_source
module M = Map.Make (String)

type row = string option * string * string (* floor, id, name *)
type state = { mutable data : row M.t; mutable names : row M.t; mutable floors : S0.t M.t }

let init () = { data = M.empty; names = M.empty; floors = M.empty }

let index s ((floor, id, name) as r) =
  s.names <- M.add name r s.names;
  Option.iter
    (fun f ->
      s.floors <- M.add f (S0.add id (Option.value ~default:S0.empty (M.find_opt f s.floors))) s.floors)
    floor

let unindex s (floor, id, name) =
  s.names <- M.remove name s.names;
  Option.iter
    (fun f ->
      let ids = S0.remove id (M.find f s.floors) in
      s.floors <- (if S0.is_empty ids then M.remove f s.floors else M.add f ids s.floors))
    floor

let in_use name = Some (Printf.sprintf "The name %s (%s) is already in use" name name)

(* The ids being generated from the names, a duplicate id never arises in the original; one is ignored here *)
let set s ((_, id, _) as r) =
  Option.iter (unindex s) (M.find_opt id s.data);
  s.data <- M.add id r s.data;
  index s r

let step s ((floor, id, name, op) : query) (emit : answer -> unit) =
  match op with
  | "create" ->
      if M.mem name s.names then emit (in_use name, S0.empty, None)
      else if not (M.mem id s.data) then set s (floor, id, name)
  | "delete" -> (
      match M.find_opt id s.data with
      | Some old ->
          unindex s old;
          s.data <- M.remove id s.data
      | None -> ())
  | "update" -> (
      match M.find_opt id s.data with
      | Some (_, _, old_name) ->
          if name <> old_name && M.mem name s.names then emit (in_use name, S0.empty, None)
          else set s (floor, id, name)
      | None -> ())
  | "floor_removed" ->
      Option.iter
        (fun f ->
          S0.iter
            (fun id ->
              let _, _, name = M.find id s.data in
              set s (None, id, name))
            (Option.value ~default:S0.empty (M.find_opt f s.floors)))
        floor
  | "by_id" -> emit (None, S0.empty, M.find_opt id s.data)
  | "by_name" -> emit (None, S0.empty, M.find_opt name s.names)
  | "by_floor" -> (
      match floor with
      | Some f ->
          let areas =
            S0.fold
              (fun id l -> M.find id s.data :: l)
              (Option.value ~default:S0.empty (M.find_opt f s.floors))
              []
          in
          emit (None, List.fold_left (fun ids (_, id, _) -> S0.add id ids) S0.empty areas, None)
      | None ->
          emit
            ( None,
              M.fold (fun id (fl, _, _) ids -> if fl = None then S0.add id ids else ids) s.data S0.empty,
              None ))
  | _ -> ()
