(* Home Assistant's design (home-assistant/core @ e751cd2b): config entries in a dict by id; devices in a dict by
   id, indexed by area (helpers/device_registry.py:1505); entities in a dict by entity id, indexed by (domain,
   platform, unique id) and by config entry, device and area, each of the last three to the set of the
   entities' ids (helpers/entity_registry.py:982). Every write goes through __setitem__ or __delitem__
   (registry.py:38, :61), which unindex the old entry and index the new one. A create answers the entity
   registered under the triple, else validates the config entry and the device (entity_registry.py:1443,
   :1164); removing a config entry removes each of its entities (:2449); removing a device removes each of its
   entities of the device's config entry and detaches the others (:1698); removing an area clears it from each
   of its devices and entities (device_registry.py:4578, entity_registry.py:2507); an area's targets are its
   entities and the entities with no area of its devices (target.py:289). A read through an index builds a new
   list of the entries of its ids, and the caller collects their ids into a new set (entity_registry.py:1108,
   :1121, device_registry.py:1556). The indexes skip absent values, which
   the original never asks for; a read of them here scans. Labels, disabled entities and the records of deleted
   ones are left out, as in the program. *)

open Generated.Entity_registry_source
module M = Map.Make (String)
module S = S0

type row = string option * string option * string option * string * string * string * string
(* area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id *)

module T = Map.Make (struct
  type t = string * string * string

  let compare = compare
end)

type state = {
  mutable entries : string M.t;  (** domain by config entry id *)
  mutable devices : string option M.t;  (** area by device id *)
  mutable devices_by_area : S.t M.t;
  mutable data : row M.t;
  mutable by_triple : string T.t;
  mutable by_entry : S.t M.t;
  mutable by_device : S.t M.t;
  mutable by_area : S.t M.t;
}

let init () =
  {
    entries = M.empty;
    devices = M.empty;
    devices_by_area = M.empty;
    data = M.empty;
    by_triple = T.empty;
    by_entry = M.empty;
    by_device = M.empty;
    by_area = M.empty;
  }

let keys v index =
  match v with Some v -> Option.value ~default:S.empty (M.find_opt v index) | None -> S.empty

let add_key v key index =
  match v with Some v -> M.add v (S.add key (keys (Some v) index)) index | None -> index

let remove_key v key index =
  match v with
  | Some v ->
      let ks = S.remove key (keys (Some v) index) in
      if S.is_empty ks then M.remove v index else M.add v ks index
  | None -> index

let unindex s ((area, entry, device, domain, eid, platform, uid) : row) =
  s.by_triple <- T.remove (domain, platform, uid) s.by_triple;
  s.by_entry <- remove_key entry eid s.by_entry;
  s.by_device <- remove_key device eid s.by_device;
  s.by_area <- remove_key area eid s.by_area

let index s ((area, entry, device, domain, eid, platform, uid) : row) =
  s.by_triple <- T.add (domain, platform, uid) eid s.by_triple;
  s.by_entry <- add_key entry eid s.by_entry;
  s.by_device <- add_key device eid s.by_device;
  s.by_area <- add_key area eid s.by_area

let set s ((_, _, _, _, eid, _, _) as r : row) =
  Option.iter (unindex s) (M.find_opt eid s.data);
  s.data <- M.add eid r s.data;
  index s r

let remove s eid =
  Option.iter
    (fun r ->
      unindex s r;
      s.data <- M.remove eid s.data)
    (M.find_opt eid s.data)

let set_device_area s id area =
  Option.iter
    (fun old ->
      s.devices_by_area <- add_key area id (remove_key old id s.devices_by_area);
      s.devices <- M.add id area s.devices)
    (M.find_opt id s.devices)

(* The entities with the attribute, by index, or for an absent value by a scan *)
let with_attr s get index v =
  match v with
  | Some _ -> keys v index
  | None -> M.fold (fun eid r ks -> if get r = None then S.add eid ks else ks) s.data S.empty

(* As get_entries_for_*: a new list of the entries of an index's ids; and their ids, as the callers collect them *)
let entries s ids = S.fold (fun e l -> M.find e s.data :: l) ids []
let ids_of rows = List.fold_left (fun ids ((_, _, _, _, eid, _, _) : row) -> S.add eid ids) S.empty rows

let read_attr s get index v =
  match v with Some _ -> ids_of (entries s (keys v index)) | None -> with_attr s get index v

let area_of ((a, _, _, _, _, _, _) : row) = a
let entry_of ((_, c, _, _, _, _, _) : row) = c
let device_of ((_, _, d, _, _, _, _) : row) = d

let devices_in s area =
  match area with
  | Some _ -> keys area s.devices_by_area
  | None -> M.fold (fun id a ds -> if a = None then S.add id ds else ds) s.devices S.empty

let answer ?error ?id ?(ids = S.empty) ?row () : answer = (error, id, ids, row)

let step s ((area, entry, device, device_id, domain, eid, entry_domain, entry_id, op, platform, uid) : query)
    (emit : answer -> unit) =
  match op with
  | "add_config_entry" ->
      if not (M.mem entry_id s.entries) then s.entries <- M.add entry_id entry_domain s.entries
  | "remove_config_entry" ->
      S.iter (remove s) (keys (Some entry_id) s.by_entry);
      s.entries <- M.remove entry_id s.entries
  | "add_device" ->
      if not (M.mem device s.devices) then begin
        s.devices <- M.add device area s.devices;
        s.devices_by_area <- add_key area device s.devices_by_area
      end
  | "move_device" -> set_device_area s device area
  | "create" -> (
      match T.find_opt (domain, platform, uid) s.by_triple with
      | Some registered -> emit (answer ~id:registered ())
      | None ->
          let or_empty = Option.value ~default:"" in
          if M.mem eid s.data then emit (answer ~error:"Entity with this ID is already registered" ())
          else if Option.fold ~none:false ~some:(fun k -> not (M.mem k s.entries)) entry then
            emit (answer ~error:("Can't link entity to unknown config entry " ^ or_empty entry) ())
          else if Option.fold ~none:false ~some:(fun k -> not (M.mem k s.devices)) device_id then
            emit (answer ~error:("Device " ^ or_empty device_id ^ " does not exist") ())
          else set s (area, entry, device_id, domain, eid, platform, uid))
  | "update" ->
      Option.iter (fun (_, c, d, dom, e, p, u) -> set s (area, c, d, dom, e, p, u)) (M.find_opt eid s.data)
  | "remove" -> remove s eid
  | "area_removed" ->
      S.iter (fun id -> set_device_area s id None) (devices_in s area);
      S.iter
        (fun e ->
          let _, c, d, dom, e, p, u = M.find e s.data in
          set s (None, c, d, dom, e, p, u))
        (with_attr s area_of s.by_area area)
  | "device_removed" ->
      S.iter
        (fun e ->
          let ((a, c, _, dom, e, p, u) as r) = M.find e s.data in
          if entry_of r = entry then remove s e else set s (a, c, None, dom, e, p, u))
        (keys (Some device) s.by_device);
      Option.iter
        (fun old ->
          s.devices_by_area <- remove_key old device s.devices_by_area;
          s.devices <- M.remove device s.devices)
        (M.find_opt device s.devices)
  | "by_entity_id" -> emit (answer ?row:(M.find_opt eid s.data) ())
  | "by_triple" -> emit (answer ?id:(T.find_opt (domain, platform, uid) s.by_triple) ())
  | "by_config_entry" -> emit (answer ~ids:(read_attr s entry_of s.by_entry entry) ())
  | "by_device" -> emit (answer ~ids:(read_attr s device_of s.by_device device_id) ())
  | "by_area" -> emit (answer ~ids:(read_attr s area_of s.by_area area) ())
  | "target_area" ->
      let devices =
        List.fold_left
          (fun ds (d, _) -> S.add d ds)
          S.empty
          (S.fold (fun d l -> (d, M.find d s.devices) :: l) (devices_in s area) [])
      in
      let through =
        S.fold
          (fun d ids ->
            List.fold_left
              (fun ids ((a, _, _, _, eid, _, _) : row) -> if a = None then S.add eid ids else ids)
              ids
              (entries s (keys (Some d) s.by_device)))
          devices S.empty
      in
      emit (answer ~ids:(S.union (read_attr s area_of s.by_area area) through) ())
  | _ -> ()
