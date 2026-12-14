(* Random EntityRegistry workloads: config entries, devices and n entities created first, then m operations
   drawn from a mix. A config entry has about per_entry entities, a device about per_device, and an area about
   per_area devices; a device belongs to a config entry, as in the original, and most of its entities do too.
   A model of the registries lets operations name present ids, except for a fraction that miss, half of them
   removed ones; creates repeat a registered triple with probability dup, as the integrations do on every
   start, and with probability miss reuse a taken entity id, an absent config entry or an absent device, or
   recreate a removed entity. Areas, devices and config entries are only ever named, as in the original,
   whose indexes skip absent values. *)

type query = Generated.Entity_registry_source.query

(* Relative weights of the operations *)
type mix = {
  by_entity_id : int;
  by_triple : int;
  by_config_entry : int;
  by_device : int;
  by_area : int;
  target_area : int;
  create : int;
  update : int;
  remove : int;
  add_device : int;
  move_device : int;
  device_removed : int;
  area_removed : int;
  add_config_entry : int;
  remove_config_entry : int;
}

(* Service calls and the UI read the registry; entities and devices are added and removed now and then, areas
   and integrations rarely. Adds and removes are balanced, counting cascades and the ones that fail or miss, to
   keep the tables at their sizes. *)
let read_heavy =
  {
    by_entity_id = 300;
    by_triple = 100;
    by_config_entry = 50;
    by_device = 100;
    by_area = 100;
    target_area = 200;
    create = 73;
    update = 30;
    remove = 23;
    add_device = 5;
    move_device = 10;
    device_removed = 5;
    area_removed = 2;
    add_config_entry = 1;
    remove_config_entry = 1;
  }

(* Reconfiguring a home *)
let write_heavy =
  {
    by_entity_id = 150;
    by_triple = 50;
    by_config_entry = 25;
    by_device = 50;
    by_area = 50;
    target_area = 75;
    create = 285;
    update = 120;
    remove = 107;
    add_device = 20;
    move_device = 30;
    device_removed = 20;
    area_removed = 5;
    add_config_entry = 3;
    remove_config_entry = 3;
  }

(* The mix at read share r (see Ratio): reads by_entity_id, by_triple, by_config_entry, by_device, by_area, target_area; writes create, update, remove, add_device, move_device, device_removed, area_removed, add_config_entry, remove_config_entry *)
let at_read_share r =
  match
    Ratio.weights r
      ~reads:
        [
          (read_heavy.by_entity_id, write_heavy.by_entity_id);
          (read_heavy.by_triple, write_heavy.by_triple);
          (read_heavy.by_config_entry, write_heavy.by_config_entry);
          (read_heavy.by_device, write_heavy.by_device);
          (read_heavy.by_area, write_heavy.by_area);
          (read_heavy.target_area, write_heavy.target_area);
        ]
      ~writes:
        [
          (read_heavy.create, write_heavy.create);
          (read_heavy.update, write_heavy.update);
          (read_heavy.remove, write_heavy.remove);
          (read_heavy.add_device, write_heavy.add_device);
          (read_heavy.move_device, write_heavy.move_device);
          (read_heavy.device_removed, write_heavy.device_removed);
          (read_heavy.area_removed, write_heavy.area_removed);
          (read_heavy.add_config_entry, write_heavy.add_config_entry);
          (read_heavy.remove_config_entry, write_heavy.remove_config_entry);
        ]
  with
  | ( [ by_entity_id; by_triple; by_config_entry; by_device; by_area; target_area ],
      [
        create;
        update;
        remove;
        add_device;
        move_device;
        device_removed;
        area_removed;
        add_config_entry;
        remove_config_entry;
      ] ) ->
      {
        by_entity_id;
        by_triple;
        by_config_entry;
        by_device;
        by_area;
        target_area;
        create;
        update;
        remove;
        add_device;
        move_device;
        device_removed;
        area_removed;
        add_config_entry;
        remove_config_entry;
      }
  | _ -> assert false

type params = {
  seed : int;
  n : int;
  m : int;
  mix : mix;
  per_device : int;  (** the average number of entities on a device *)
  per_entry : int;  (** the average number of entities of a config entry *)
  per_area : int;  (** the average number of devices in an area *)
  miss : float;  (** the fraction of operations naming an absent id, and of creates failing a check *)
  dup : float;  (** the fraction of creates repeating a registered triple *)
}

let default =
  {
    seed = 0;
    n = 1000;
    m = 10000;
    mix = read_heavy;
    per_device = 4;
    per_entry = 20;
    per_area = 8;
    miss = 0.1;
    dup = 0.2;
  }

let q ?area ?entry ?(device = "") ?device_id ?(domain = "") ?(eid = "") ?(entry_domain = "") ?(entry_id = "")
    ?(platform = "") ?(uid = "") op : query =
  (area, entry, device, device_id, domain, eid, entry_domain, entry_id, op, platform, uid)

let integrations = [| "hue"; "zha"; "zwave_js"; "mqtt"; "esphome"; "shelly" |]
let domains = [| "light"; "sensor"; "binary_sensor"; "switch"; "climate" |]

type entity = {
  eid : string;
  domain : string;
  platform : string;
  uid : string;
  entry : string option;
  device : string option;
}

let generate p : query list * query list =
  let rs = Random.State.make [| p.seed |] in
  let chance f = Random.State.float rs 1. < f in
  let choose q = Pool.choose rs q in
  let pick a = a.(Random.State.int rs (Array.length a)) in
  let fresh = ref 0 in
  let next () =
    incr fresh;
    !fresh
  in
  (* Config entries as (id, domain), devices as (id, config entry), entities, and areas; with each config
     entry's and device's entities, and each triple's entity *)
  let entries = Pool.create fst and gone_entries = Pool.create fst in
  let devices = Pool.create fst and gone_devices = Pool.create fst in
  let entities = Pool.create (fun e -> e.eid) and gone_entities = Pool.create (fun e -> e.eid) in
  let areas = Pool.create Fun.id and gone_areas = Pool.create Fun.id in
  let of_entry = Hashtbl.create 16 and of_device = Hashtbl.create 16 and triples = Hashtbl.create 16 in
  let members tbl k =
    match Hashtbl.find_opt tbl k with
    | Some m -> m
    | None ->
        let m = Hashtbl.create 4 in
        Hashtbl.replace tbl k m;
        m
  in
  let insert e =
    Pool.add entities e;
    Hashtbl.replace triples (e.domain, e.platform, e.uid) e.eid;
    Option.iter (fun c -> Hashtbl.replace (members of_entry c) e.eid ()) e.entry;
    Option.iter (fun d -> Hashtbl.replace (members of_device d) e.eid ()) e.device
  in
  let delete eid =
    Option.iter
      (fun e ->
        Hashtbl.remove triples (e.domain, e.platform, e.uid);
        Option.iter (fun c -> Hashtbl.remove (members of_entry c) eid) e.entry;
        Option.iter (fun d -> Hashtbl.remove (members of_device d) eid) e.device;
        Pool.add gone_entities e)
      (Pool.remove entities eid)
  in
  (* A present id, or with probability miss (or if none is present) an old or a fresh one *)
  let target live gone fresh_one =
    match choose live with
    | Some r when not (chance p.miss) -> r
    | _ -> ( match choose gone with Some r when chance 0.5 -> r | _ -> fresh_one ())
  in
  let new_entry () = (Printf.sprintf "entry_%d" (next ()), pick integrations) in
  let new_device () = (Printf.sprintf "device_%d" (next ()), Option.map fst (choose entries)) in
  let new_area () = Printf.sprintf "area_%d" (next ()) in
  let some_entry () = target entries gone_entries new_entry in
  let absent gone fresh_one =
    match choose gone with Some (id, _) when chance 0.5 -> id | _ -> fst (fresh_one ())
  in
  let some_device () = target devices gone_devices new_device in
  let some_area () = target areas gone_areas new_area in
  (* An area for a new or moved device: a present one, or now and then a new one; or a tenth of the time none *)
  let area_for_device () =
    if chance 0.1 then None
    else
      match choose areas with
      | Some a when not (chance (1. /. float p.per_area)) -> Some a
      | _ ->
          let a = new_area () in
          Pool.add areas a;
          Some a
  in
  (* Most entities take their device's area; a fifth have their own *)
  let area_for_entity () = if chance 0.2 then choose areas else None in
  let add_config_entry () =
    let id, dom =
      match choose entries with
      | Some (id, _) when chance p.miss -> (id, pick integrations)
      | _ -> new_entry ()
    in
    if not (Pool.mem entries id) then Pool.add entries (id, dom);
    q ~entry_id:id ~entry_domain:dom "add_config_entry"
  in
  let remove_config_entry () =
    let ((id, _) as c) = some_entry () in
    Option.iter
      (fun m -> List.iter delete (Hashtbl.fold (fun eid () l -> eid :: l) m []))
      (Hashtbl.find_opt of_entry id);
    if Pool.mem entries id then begin
      ignore (Pool.remove entries id);
      Pool.add gone_entries c
    end;
    q ~entry_id:id "remove_config_entry"
  in
  let add_device () =
    let ((id, _) as d) = match choose devices with Some d when chance p.miss -> d | _ -> new_device () in
    if not (Pool.mem devices id) then Pool.add devices d;
    q ?area:(area_for_device ()) ~device:id "add_device"
  in
  let move_device () =
    let id, _ = some_device () in
    q ?area:(area_for_device ()) ~device:id "move_device"
  in
  (* As the program does: removes the device's entities of the given config entry and detaches the others *)
  let device_removed () =
    let ((id, home) as d) = some_device () in
    let entry = if chance p.miss then Option.map fst (choose entries) else home in
    Option.iter
      (fun m ->
        Hashtbl.iter
          (fun eid () ->
            match Pool.find entities eid with
            | Some e when e.entry = entry -> delete eid
            | Some e ->
                delete eid;
                insert { e with device = None }
            | None -> ())
          (Hashtbl.copy m))
      (Hashtbl.find_opt of_device id);
    if Pool.mem devices id then begin
      ignore (Pool.remove devices id);
      Pool.add gone_devices d
    end;
    q ?entry ~device:id "device_removed"
  in
  let area_removed () =
    let a = some_area () in
    if Pool.mem areas a then begin
      ignore (Pool.remove areas a);
      Pool.add gone_areas a
    end;
    q ~area:a "area_removed"
  in
  (* A new entity: mostly on a device and of the device's config entry *)
  let new_entity () =
    let n = next () in
    let any_entry () = Option.map fst (choose entries) in
    let device, entry =
      match choose devices with
      | Some (d, Some home) when chance 0.8 ->
          (Some d, if chance 0.9 && Pool.mem entries home then Some home else any_entry ())
      | Some (d, None) when chance 0.8 -> (Some d, any_entry ())
      | _ -> (None, if chance 0.9 then any_entry () else None)
    in
    let domain = pick domains in
    let platform =
      match Option.bind entry (Pool.find entries) with Some (_, dom) -> dom | None -> "template"
    in
    {
      eid = Printf.sprintf "%s.e_%d" domain n;
      domain;
      platform;
      uid = Printf.sprintf "uid_%d" n;
      entry;
      device;
    }
  in
  let create_query e area =
    q ?area ?entry:e.entry ?device_id:e.device ~domain:e.domain ~eid:e.eid ~platform:e.platform ~uid:e.uid
      "create"
  in
  (* As the program does: a create succeeds if the triple and entity id are free and the references present *)
  let create () =
    let e =
      if chance p.dup && Pool.size entities > 0 then
        { (Option.get (choose entities)) with eid = (new_entity ()).eid }
      else if chance p.miss then
        match Random.State.int rs 4 with
        | 0 -> (
            match choose entities with
            | Some t -> { (new_entity ()) with eid = t.eid }
            | None -> new_entity ())
        | 1 -> { (new_entity ()) with entry = Some (absent gone_entries new_entry) }
        | 2 -> { (new_entity ()) with device = Some (absent gone_devices new_device) }
        | _ -> ( match choose gone_entities with Some e -> e | None -> new_entity ())
      else new_entity ()
    in
    let present tbl = function Some k -> Pool.mem tbl k | None -> true in
    if
      (not (Hashtbl.mem triples (e.domain, e.platform, e.uid)))
      && (not (Pool.mem entities e.eid))
      && present entries e.entry && present devices e.device
    then insert e;
    create_query e (area_for_entity ())
  in
  let an_entity () =
    target entities gone_entities (fun () -> { (new_entity ()) with entry = None; device = None })
  in
  let update () = q ?area:(area_for_entity ()) ~eid:(an_entity ()).eid "update" in
  let remove () =
    let e = an_entity () in
    delete e.eid;
    q ~eid:e.eid "remove"
  in
  let by_entity_id () = q ~eid:(an_entity ()).eid "by_entity_id" in
  let by_triple () =
    let e = an_entity () in
    q ~domain:e.domain ~platform:e.platform ~uid:e.uid "by_triple"
  in
  let by_config_entry () = q ~entry:(fst (some_entry ())) "by_config_entry" in
  let by_device () = q ~device_id:(fst (some_device ())) "by_device" in
  let by_area () = q ~area:(some_area ()) "by_area" in
  let target_area () = q ~area:(some_area ()) "target_area" in
  let mx = p.mix in
  let ops =
    [
      (mx.by_entity_id, by_entity_id);
      (mx.by_triple, by_triple);
      (mx.by_config_entry, by_config_entry);
      (mx.by_device, by_device);
      (mx.by_area, by_area);
      (mx.target_area, target_area);
      (mx.create, create);
      (mx.update, update);
      (mx.remove, remove);
      (mx.add_device, add_device);
      (mx.move_device, move_device);
      (mx.device_removed, device_removed);
      (mx.area_removed, area_removed);
      (mx.add_config_entry, add_config_entry);
      (mx.remove_config_entry, remove_config_entry);
    ]
  in
  let total = List.fold_left (fun s (w, _) -> s + w) 0 ops in
  let pick_op () =
    let rec go k = function
      | [ (_, f) ] -> f
      | (w, f) :: l -> if k < w then f else go (k - w) l
      | [] -> assert false
    in
    go (Random.State.int rs total) ops ()
  in
  let setup =
    let entries_q =
      List.init
        (max 1 (p.n / p.per_entry))
        (fun _ ->
          let ((id, dom) as c) = new_entry () in
          Pool.add entries c;
          q ~entry_id:id ~entry_domain:dom "add_config_entry")
    in
    let devices_q =
      List.init
        (max 1 (p.n * 4 / 5 / p.per_device))
        (fun _ ->
          let ((id, _) as d) = new_device () in
          Pool.add devices d;
          q ?area:(area_for_device ()) ~device:id "add_device")
    in
    let entities_q =
      List.init p.n (fun _ ->
          let e = new_entity () in
          insert e;
          create_query e (area_for_entity ()))
    in
    (* Not @, which overflows the stack on a list of about 800k *)
    List.rev_append (List.rev entries_q) (List.rev_append (List.rev devices_q) entities_q)
  in
  (setup, List.init p.m (fun _ -> pick_op ()))
