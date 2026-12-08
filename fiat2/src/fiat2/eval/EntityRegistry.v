(* Inspired by: home-assistant/core homeassistant/helpers/entity_registry.py:982 @ e751cd2b; the device registry at
     helpers/device_registry.py:1529; the resolution of a service call's target at helpers/target.py:289
   Motivation: Home Assistant's entity registry records every entity of a home (a light, a sensor, ...) with
     the config entry (the configured connection to a device brand or service, such as Hue), device and area
     it belongs to, for lookup by entity id, by (domain, platform, unique id) and by each of the three; the
     device registry records each device with its area, as devices are added and moved between areas. Removing
     a config entry removes its entities, removing a device removes or detaches its entities, and removing an
     area detaches its devices and entities. A service call that targets an area, such as turning off the
     kitchen's lights, acts on the entities placed in the area and on those with no area of their own whose
     device is in it, collected into a set of entity ids; the search behind the UI's list of related items
     likewise collects the entities of a config entry, device or area into a set. The original keeps entity
     and device ids unique, as the keys of its registries' dicts, and its create returns the entity already
     registered under the same triple and rejects an entity whose config entry or device does not exist. Here
     all of these are declared constraints, checked on every write; a create of a registered triple answers
     the entity registered under it, as the original's does, and one breaking another constraint answers the
     original's error message for it.
   Patterns: unique-key check on insert; foreign-key check on insert; rejection with a reason; key on several
     attributes; point lookup by a unique attribute; group lookup by an attribute; join through a foreign key;
     update by a unique attribute; update by an attribute; update of referenced rows; delete by a unique
     attribute; delete by an attribute; delete by an attribute and a further condition; delete with cascade;
     several indexes on one table; table replaced by its indexes.
   Expected: every key check, foreign-key check and lookup is an index probe, those giving the reason for a
     rejection too; the join's conditions are moved onto the generators they test, so the area's targets are
     its bucket in the entity index by area together with, for each device in its bucket in the device index
     by area, that device's bucket in the entity index by device;
     the delete by device and config entry filters the device's bucket, moving a device needs no foreign-key
     check, every write maintains all eight indexes incrementally, and the three lists are erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.Cleanup fiat2.FlatmapForms fiat2.KeyForms fiat2.index.ShareLookup fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl :=
  [("area_id", TOption TString); ("config_entry_id", TOption TString); ("device_id", TOption TString);
   ("domain", TString); ("entity_id", TString); ("platform", TString); ("unique_id", TString)].

Definition row_ty := TRecord row_tl.

Definition entry_ty := TRecord [("domain", TString); ("id", TString)].

Definition device_ty := TRecord [("area_id", TOption TString); ("id", TString)].

Definition query_ty :=
  TRecord [("area_id", TOption TString); ("config_entry_id", TOption TString); ("device", TString);
           ("device_id", TOption TString); ("domain", TString); ("entity_id", TString); ("entry_domain", TString); ("entry_id", TString);
           ("op", TString); ("platform", TString); ("unique_id", TString)].

Definition answer_ty :=
  TRecord [("error", TOption TString); ("id", TOption TString); ("ids", TSet TString); ("row", TOption row_ty)].

Definition answer_fields :=
  [("error", EAtom (ANone (Some TString))); ("id", EAtom (ANone (Some TString))); ("ids", EAtom (AEmptySet (Some TString)));
   ("row", EAtom (ANone (Some row_ty)))].

Definition Gstore : tenv := map.put map.empty "out" (TList answer_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query :=
  ERecord [("area_id", field "area_id"); ("config_entry_id", field "config_entry_id");
           ("device_id", field "device_id"); ("domain", field "domain"); ("entity_id", field "entity_id");
           ("platform", field "platform"); ("unique_id", field "unique_id")].

Definition attr_is (attr : string) (k : expr) := EBinop OEq (EAccess (EVar "e") attr) k.

Definition by_attr (attr : string) (k : expr) := flatmap_filter_list (ELoc "entities") "e" (attr_is attr k) "e" None None.

Definition the (l : expr) (r : expr) := EFold l (EAtom (ANone None)) "e" "found" (EUnop OSome r).

Definition the_of (t : type) (l : expr) (r : expr) := EFold l (EAtom (ANone (Some t))) "e" "found" (EUnop OSome r).

Definition remove_where (attr : string) (k : expr) :=
  flatmap_filter_list (ELoc "entities") "e" (EUnop ONot (attr_is attr k)) "e" None None.

Definition with_attr (a : string) (v : expr) :=
  ERecord (List.map (fun '(f, _) => (f, if String.eqb f a then v else EAccess (EVar "e") f)) row_tl).

Definition with_area := with_attr "area_id".

Definition with_device := with_attr "device_id".

Definition update_where (attr : string) (k new : expr) :=
  EFlatmap LikeList (ELoc "entities") "e" (EBinop OCons (EIf (attr_is attr k) new (EVar "e")) (EAtom (ANil None))).

Definition the_device := EUnop OSome (field "device").

Definition remove_of_device :=
  flatmap_filter_list (ELoc "entities") "e"
    (EUnop ONot (EBinop OAnd (attr_is "device_id" the_device) (attr_is "config_entry_id" (field "config_entry_id"))))
    "e" None None.

Definition device_of_query := ERecord [("area_id", field "area_id"); ("id", field "device")].

Definition moved_device := ERecord [("area_id", field "area_id"); ("id", EAccess (EVar "d") "id")].

Definition update_devices (attr : string) (k new : expr) :=
  EFlatmap LikeList (ELoc "devices") "d"
    (EBinop OCons (EIf (EBinop OEq (EAccess (EVar "d") attr) k) new (EVar "d")) (EAtom (ANil None))).

Definition move_device := update_devices "id" (field "device") moved_device.

Definition cleared_device := ERecord [("area_id", EAtom (ANone None)); ("id", EAccess (EVar "d") "id")].

Definition remove_device :=
  flatmap_filter_list (ELoc "devices") "d" (EUnop ONot (EBinop OEq (EAccess (EVar "d") "id") (field "device"))) "d" None None.

Definition emit (f : string) (e : expr) := SAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")) SSkip.

Definition guard (p e : expr) := EIf p e (EAtom (ANil None)).

Definition ids_by (attr : string) :=
  EUnop OSetOfList
    (EFlatmap LikeList (ELoc "entities") "e" (guard (attr_is attr (field attr)) (EBinop OCons (EAccess (EVar "e") "entity_id") (EAtom (ANil None))))).

Definition through_devices :=
  EFlatmap LikeList (ELoc "devices") "d"
    (EFlatmap LikeList (ELoc "entities") "e"
       (guard (EBinop OEq (EAccess (EVar "d") "area_id") (field "area_id"))
          (guard (attr_is "device_id" (EUnop OSome (EAccess (EVar "d") "id")))
             (guard (attr_is "area_id" (EAtom (ANone None))) (EBinop OCons (EAccess (EVar "e") "entity_id") (EAtom (ANil None))))))).

Definition targets := EBinop OSetUnion (ids_by "area_id") (EUnop OSetOfList through_devices).

Definition entry_of_query := ERecord [("domain", field "entry_domain"); ("id", field "entry_id")].

Definition triple := ["domain"; "platform"; "unique_id"].

Definition by_triple :=
  flatmap_filter_list (ELoc "entities") "e"
    (EBinop OAnd (attr_is "domain" (field "domain"))
       (EBinop OAnd (attr_is "platform" (field "platform")) (attr_is "unique_id" (field "unique_id"))))
    "e" None None.

Definition is_some (e : expr) := EOptMatch e (EAtom (ABool false)) "_" (EAtom (ABool true)).

Definition or_empty (e : expr) := EOptMatch e (EAtom (AString "")) "_s" (EVar "_s").

Definition str (s : string) := EAtom (AString s).

Definition rejection (registered taken entry_missing : expr) :=
  EOptMatch registered
    (answer answer_fields "error"
       (EUnop OSome
          (EIf taken (str "Entity with this ID is already registered")
             (EIf entry_missing
                (EBinop OConcatString (str "Can't link entity to unknown config entry ") (or_empty (field "config_entry_id")))
                (EBinop OConcatString (str "Device ")
                   (EBinop OConcatString (or_empty (field "device_id")) (str " does not exist")))))))
    "_id" (answer answer_fields "id" (EUnop OSome (EVar "_id"))).

Definition registered := the_of TString by_triple (EAccess (EVar "e") "entity_id").

Definition taken := is_some (the_of row_ty (by_attr "entity_id" (field "entity_id")) (EVar "e")).

Definition entry_missing :=
  EOptMatch (field "config_entry_id") (EAtom (ABool false)) "_k"
    (EUnop ONot
       (is_some
          (the_of entry_ty
             (flatmap_filter_list (ELoc "config_entries") "c" (EBinop OEq (EAccess (EVar "c") "id") (EVar "_k")) "c" None None)
             (EVar "e")))).

Definition rejected := rejection registered taken entry_missing.

Definition remove_entry :=
  flatmap_filter_list (ELoc "config_entries") "c" (EUnop ONot (EBinop OEq (EAccess (EVar "c") "id") (field "entry_id")))
    "c" None None.

(* table config_entries : list {domain: string, id: string} where unique(id) in
   table devices : list {area_id: option string, id: string} where unique(id) in
   table entities : list {area_id: option string, config_entry_id: option string, device_id: option string,
                          domain: string, entity_id: string, platform: string, unique_id: string}
     where unique(entity_id), unique(domain, platform, unique_id), config_entry_id -> config_entries.id,
           device_id -> devices.id in
   for q in queries:
     switch q.op:
       'add_config_entry': config_entries := {domain: q.entry_domain, id: q.entry_id} :: config_entries
       'remove_config_entry':
         entities := [e | e <- entities, e.config_entry_id != some(q.entry_id)];
         config_entries := [c | c <- config_entries, c.id != q.entry_id]
       'add_device':      devices := {area_id: q.area_id, id: q.device} :: devices
       'move_device':     devices := [if d.id == q.device then {area_id: q.area_id, id: d.id} else d | d <- devices]
       'create':
         entities := q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id} :: entities
         otherwise out <~ match registered with
                          | none -> {error: some(rejection)}
                          | some i -> {id: some(i)}
       'update':          entities := [if e.entity_id == q.entity_id then {e with area_id: q.area_id} else e | e <- entities]
       'remove':          entities := [e | e <- entities, e.entity_id != q.entity_id]
       'area_removed':
         devices := [if d.area_id == q.area_id then {area_id: none, id: d.id} else d | d <- devices];
         entities := [if e.area_id == q.area_id then {e with area_id: none} else e | e <- entities]
       'device_removed':
         entities := [e | e <- entities, !(e.device_id == some(q.device) && e.config_entry_id == q.config_entry_id)];
         entities := [if e.device_id == some(q.device) then {e with device_id: none} else e | e <- entities];
         devices := [d | d <- devices, d.id != q.device]
       'by_entity_id':    out <~ {row: fold([e | e <- entities, e.entity_id == q.entity_id], none, (found, e) -> some(e))}
       'by_triple':
         out <~ {id: fold([e | e <- entities, e.domain == q.domain && e.platform == q.platform && e.unique_id == q.unique_id],
                          none, (found, e) -> some(e.entity_id))}
       'by_config_entry': out <~ {ids: set([e.entity_id | e <- entities, e.config_entry_id == q.config_entry_id])}
       'by_device':       out <~ {ids: set([e.entity_id | e <- entities, e.device_id == q.device_id])}
       'by_area':         out <~ {ids: set([e.entity_id | e <- entities, e.area_id == q.area_id])}
       'target_area':
         out <~ {ids: set([e.entity_id | e <- entities, e.area_id == q.area_id])
                      ∪ set([e.entity_id | d <- devices, e <- entities, d.area_id == q.area_id, e.device_id == some(d.id),
                                           e.area_id == none])}
   where registered = fold([e | e <- entities, e.domain == q.domain && e.platform == q.platform && e.unique_id == q.unique_id],
                           none, (found, e) -> some(e.entity_id)),
         rejection = if taken then 'Entity with this ID is already registered'
                     else if entry_missing then 'Can't link entity to unknown config entry ' ++ (q.config_entry_id ?? '')
                     else 'Device ' ++ (q.device_id ?? '') ++ ' does not exist',
         taken = match fold([e | e <- entities, e.entity_id == q.entity_id], none, (found, e) -> some(e)) with
                 none -> false | some _ -> true,
         entry_missing = match q.config_entry_id with
                         | none -> false
                         | some k -> !(match fold([c | c <- config_entries, c.id == k], none, (found, e) -> some(e)) with
                                       none -> false | some _ -> true) *)
Definition source : scommand :=
  SLetConstrained "config_entries" entry_ty [("_r", unique_cond "config_entries" ["id"] entry_ty)]
  (SLetConstrained "devices" device_ty [("_r", unique_cond "devices" ["id"] device_ty)]
  (SLetConstrained "entities" row_ty
    [("_r", unique_cond "entities" ["entity_id"] row_ty);
     ("_r", unique_cond "entities" triple row_ty);
     ("_r", foreign_key_cond "config_entries" "id" "config_entry_id");
     ("_r", foreign_key_cond "devices" "id" "device_id")]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add_config_entry")
          (SAssign "config_entries" (EBinop OCons entry_of_query (ELoc "config_entries")) SSkip)
       (SIf (op_is "remove_config_entry")
          (SSeq (SAssign "entities" (remove_where "config_entry_id" (EUnop OSome (field "entry_id"))) SSkip)
             (SAssign "config_entries" remove_entry SSkip))
       (SIf (op_is "add_device") (SAssign "devices" (EBinop OCons device_of_query (ELoc "devices")) SSkip)
       (SIf (op_is "move_device") (SAssign "devices" move_device SSkip)
       (SIf (op_is "create")
          (SAssign "entities" (EBinop OCons row_of_query (ELoc "entities"))
             (SAssign "out" (EBinop OCons rejected (ELoc "out")) SSkip))
       (SIf (op_is "update")
          (SAssign "entities" (update_where "entity_id" (field "entity_id") (with_area (field "area_id"))) SSkip)
       (SIf (op_is "remove") (SAssign "entities" (remove_where "entity_id" (field "entity_id")) SSkip)
       (SIf (op_is "area_removed")
          (SSeq (SAssign "devices" (update_devices "area_id" (field "area_id") cleared_device) SSkip)
             (SAssign "entities" (update_where "area_id" (field "area_id") (with_area (EAtom (ANone None)))) SSkip))
       (SIf (op_is "device_removed")
          (SSeq (SAssign "entities" remove_of_device SSkip)
             (SSeq (SAssign "entities" (update_where "device_id" the_device (with_device (EAtom (ANone None)))) SSkip)
                (SAssign "devices" remove_device SSkip)))
       (SIf (op_is "by_entity_id") (emit "row" (the (by_attr "entity_id" (field "entity_id")) (EVar "e")))
       (SIf (op_is "by_triple") (emit "id" (the by_triple (EAccess (EVar "e") "entity_id")))
       (SIf (op_is "by_config_entry") (emit "ids" (ids_by "config_entry_id"))
       (SIf (op_is "by_device") (emit "ids" (ids_by "device_id"))
       (SIf (op_is "by_area") (emit "ids" (ids_by "area_id"))
       (SIf (op_is "target_area") (emit "ids" targets)
          SSkip)))))))))))))))))).

Definition annotated :=
  {| program := source;
     indexes := [("config_entries", [UniqIdx ["id"]]);
                 ("devices", [UniqIdx ["id"]; DictIdx "area_id"]);
                 ("entities", [UniqIdx ["entity_id"]; UniqIdx triple; DictIdx "config_entry_id";
                               DictIdx "device_id"; DictIdx "area_id"])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "entities") "idx") tag.

Definition probe (tag : string) (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AEmptyBag None)) "_r"
    (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition bucket (tag : string) (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AEmptyBag None)) "_b" (EVar "_b").

Definition key_guard (tag : string) (ks : list string) :=
  ELet row_of_query "_pk_row" (EBinop OEq (probe tag (key_at ks (EVar "_pk_row"))) (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition row_t := Some row_ty.

Definition of_entry := ESort LikeBag (bucket "idx2" (EUnop OSome (field "entry_id"))).

Definition entry_idx := EAccess (EAccess (ELoc "config_entries") "idx") "idx0".

Definition entry_probe (k : expr) :=
  EOptMatch (EBinop OLookup entry_idx k) (EAtom (AEmptyBag None)) "_r"
    (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition dev_at (tag : string) := EAccess (EAccess (ELoc "devices") "idx") tag.

Definition dev_probe (k : expr) :=
  EOptMatch (EBinop OLookup (dev_at "idx0") k) (EAtom (AEmptyBag None)) "_r"
    (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition device_key_guard :=
  ELet device_of_query "_pk_row" (EBinop OEq (dev_probe (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None))).

Definition write_devices (i0 i1 : expr) := CAssign "devices" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1)])]).

Definition cleared_device_t := ERecord [("area_id", EAtom (ANone (Some TString))); ("id", EAccess (EVar "d") "id")].

Definition devices_in_area := ESort LikeBag (EOptMatch (EBinop OLookup (dev_at "idx1") (field "area_id")) (EAtom (AEmptyBag None)) "_b" (EVar "_b")).

Definition device_row (body : expr) :=
  EOptMatch (EBinop OLookup (dev_at "idx0") (field "device")) (dev_at "idx1") "_tup" (ELet (dev_at "idx1") "_acc" body).

Definition entry_key_guard :=
  ELet entry_of_query "_pk_row" (EBinop OEq (entry_probe (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None))).

Definition fk_guard :=
  ELet row_of_query "_r"
    (EOptMatch (EAccess (EVar "_r") "config_entry_id") (EAtom (ABool true)) "_k"
       (EUnop ONot (EBinop OEq (entry_probe (EVar "_k")) (EAtom (AEmptyBag None))))).

Definition device_fk_guard :=
  ELet row_of_query "_r"
    (EOptMatch (EAccess (EVar "_r") "device_id") (EAtom (ABool true)) "_k"
       (EUnop ONot (EBinop OEq (dev_probe (EVar "_k")) (EAtom (AEmptyBag None))))).

Definition write_entries (i0 : expr) := CAssign "config_entries" (ERecord [("idx", ERecord [("idx0", i0)])]).

Definition in_area := ESort LikeBag (bucket "idx4" (field "area_id")).

Definition moved := with_area (field "area_id").

Definition cleared := with_area (EAtom (ANone (Some TString))).

Definition delete_id := EBinop ODelete (idx_at "idx0") (field "entity_id").

Definition delete_triple :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "entity_id")) (idx_at "idx1") "_r"
    (EBinop ODelete (idx_at "idx1") (key_at triple (EVar "_r"))).

Definition update_into (tag : string) (ks : list string) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "entity_id")) (idx_at tag) "_r"
    (ELet (idx_at tag) "_acc" (ELet (ELet (EVar "_r") "e" moved) "_tup" (uniq_body ks "_tup" "_acc"))).

Definition remove_rows (rows : expr) (tag attr : string) :=
  EFold rows (idx_at tag) "_tup" "_acc" (dict_remove_body attr "_tup" "_acc" "_b").

Definition update_rows (rows : expr) (tag attr : string) (new : expr) :=
  EFold rows (idx_at tag) "_tup" "_acc" (dict_update_body attr "e" new).

Definition of_device_entry :=
  ESort LikeBag
    (flatmap_filter_bag (bucket "idx3" the_device) "e" (attr_is "config_entry_id" (field "config_entry_id")) "e"
       row_t row_t).

Definition on_device := ESort LikeBag (bucket "idx3" the_device).

Definition unplugged := with_device (EAtom (ANone (Some TString))).

Definition clear_rows (rows new : expr) (tag : string) (ks : list string) :=
  EFold rows (idx_at tag) "_tup" "_acc" (uniq_insert_body ks "e" new).

Definition by_id_row (tag : string) (body : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "entity_id")) (idx_at tag) "_tup" (ELet (idx_at tag) "_acc" body).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition registered_t :=
  EOptMatch (EBinop OLookup (idx_at "idx1") (key_at triple (EVar "q"))) (EAtom (ANone (Some TString))) "e"
    (EUnop OSome (EAccess (EVar "e") "entity_id")).

Definition taken_t := is_some (EBinop OLookup (idx_at "idx0") (field "entity_id")).

Definition entry_missing_t :=
  EOptMatch (field "config_entry_id") (EAtom (ABool false)) "_k" (EUnop ONot (is_some (EBinop OLookup entry_idx (EVar "_k")))).

Definition rejected_t := rejection registered_t taken_t entry_missing_t.

Definition ids_in (tag attr : string) :=
  flatmap_proj_set (EUnop OSetOfBag (bucket tag (field attr))) "e" (EAccess (EVar "e") "entity_id") (Some TString).

Definition targets_t :=
  EBinop OSetUnion (ids_in "idx4" "area_id")
    (EFlatmap LikeSet (EUnop OSetOfBag (EOptMatch (EBinop OLookup (dev_at "idx1") (field "area_id")) (EAtom (AEmptyBag None)) "_b" (EVar "_b"))) "d"
       (EFlatmap LikeSet (EUnop OSetOfBag (bucket "idx3" (EUnop OSome (EAccess (EVar "d") "id")))) "e"
          (EIf (attr_is "area_id" (EAtom (ANone (Some TString))))
             (EBinop OSetInsert (EAtom (AEmptySet (Some TString))) (EAccess (EVar "e") "entity_id"))
             (EAtom (AEmptySet (Some TString)))))).

Definition write (i0 i1 i2 i3 i4 : expr) :=
  CAssign "entities" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2); ("idx3", i3); ("idx4", i4)])]).


(* A write whose lookup s the cleanup makes once, as _found *)
Definition shared_write (s : expr) (i0 i1 i2 i3 i4 : expr) := CAssign "entities" (shared_idxs s "_found" [("idx0", i0); ("idx1", i1); ("idx2", i2); ("idx3", i3); ("idx4", i4)]).

Definition shared_write_devices (s : expr) (i0 i1 : expr) := CAssign "devices" (shared_idxs s "_found" [("idx0", i0); ("idx1", i1)]).

(* let mut config_entries = {idx0 = unique_index(id)} in
   let mut devices = {idx0 = unique_index(id), idx1 = bag_index(area_id)} in
   let mut entities = {idx0 = unique_index(entity_id), idx1 = unique_index(domain, platform, unique_id),
                       idx2 = bag_index(config_entry_id), idx3 = bag_index(device_id), idx4 = bag_index(area_id)} in
   for q in queries:
     switch q.op:
       'add_config_entry':
         if bag(cf0[q.entry_id]) == {||} then let c = {domain: q.entry_domain, id: q.entry_id} in cf0 := cf0[c.id := c]
       'remove_config_entry':
         let found = en2[some(q.entry_id)] in
         en0, en1, en2, en3, en4 :=
           fold(of_entry, en0, (d, e) -> d - e.entity_id),
           fold(of_entry, en1, (d, e) -> d - key(e)),
           en2 - some(q.entry_id),
           fold(of_entry, en3, (d, e) -> d[e.device_id -= {|e|}]),
           fold(of_entry, en4, (d, e) -> d[e.area_id -= {|e|}]);
         if (en2[some(q.entry_id)] ?? {||}) == {||} then cf0 := cf0 - q.entry_id
       'add_device':
         if bag(dv0[q.device]) == {||} then
           let d = {area_id: q.area_id, id: q.device} in dv0, dv1 := dv0[d.id := d], dv1[d.area_id += {|d|}]
       'move_device':
         let found = dv0[q.device] in
         dv0, dv1 :=
           match found with none -> dv0 | some d -> dv0[d.id := {d with area_id: q.area_id}],
           match found with none -> dv1 | some d -> dv1[d.area_id -= {|d|}][q.area_id += {|{d with area_id: q.area_id}|}]
       'create':
         if bag(en0[q.entity_id]) == {||} && bag(en1[key(q)]) == {||}
            && (match q.config_entry_id with none -> true | some k -> bag(cf0[k]) != {||})
            && (match q.device_id with none -> true | some k -> bag(dv0[k]) != {||}) then
           let r = q{area_id, config_entry_id, device_id, domain, entity_id, platform, unique_id} in
           en0, en1, en2, en3, en4 :=
             en0[r.entity_id := r], en1[key(r) := r], en2[r.config_entry_id += {|r|}], en3[r.device_id += {|r|}],
             en4[r.area_id += {|r|}]
         else out <~ match registered with
                     | none -> {error: some(rejection)}
                     | some i -> {id: some(i)}
       'update':
         let found = en0[q.entity_id] in
         en0, en1, en2, en3, en4 :=
           match found with none -> en0 | some e -> en0[e.entity_id := moved(e)],
           match found with none -> en1 | some e -> en1[key(e) := moved(e)],
           match found with none -> en2 | some e -> en2[e.config_entry_id: {|e|} ~> {|moved(e)|}],
           match found with none -> en3 | some e -> en3[e.device_id: {|e|} ~> {|moved(e)|}],
           match found with none -> en4 | some e -> en4[e.area_id -= {|e|}][q.area_id += {|moved(e)|}]
       'remove':
         let found = en0[q.entity_id] in
         en0, en1, en2, en3, en4 :=
           en0 - q.entity_id,
           match found with none -> en1 | some e -> en1 - key(e),
           match found with none -> en2 | some e -> en2[e.config_entry_id -= {|e|}],
           match found with none -> en3 | some e -> en3[e.device_id -= {|e|}],
           match found with none -> en4 | some e -> en4[e.area_id -= {|e|}]
       'area_removed':
         let found = dv1[q.area_id] in
         dv0, dv1 :=
           fold(devices_in_area, dv0, (d, x) -> d[x.id := {area_id: none, id: x.id}]),
           fold(devices_in_area, dv1, (d, x) -> d[x.area_id -= {|x|}][none += {|{area_id: none, id: x.id}|}]);
         let found = en4[q.area_id] in
         en0, en1, en2, en3, en4 :=
           fold(in_area, en0, (d, e) -> d[e.entity_id := cleared(e)]),
           fold(in_area, en1, (d, e) -> d[key(e) := cleared(e)]),
           fold(in_area, en2, (d, e) -> d[e.config_entry_id: {|e|} ~> {|cleared(e)|}]),
           fold(in_area, en3, (d, e) -> d[e.device_id: {|e|} ~> {|cleared(e)|}]),
           fold(in_area, en4, (d, e) -> d[e.area_id -= {|e|}][none += {|cleared(e)|}])
       'device_removed':
         let found = en3[some(q.device)] in
         en0, en1, en2, en3, en4 :=
           fold(of_device_entry, en0, (d, e) -> d - e.entity_id),
           fold(of_device_entry, en1, (d, e) -> d - key(e)),
           fold(of_device_entry, en2, (d, e) -> d[e.config_entry_id -= {|e|}]),
           fold(of_device_entry, en3, (d, e) -> d[e.device_id -= {|e|}]),
           fold(of_device_entry, en4, (d, e) -> d[e.area_id -= {|e|}]);
         let found = en3[some(q.device)] in
         en0, en1, en2, en3, en4 :=
           fold(on_device, en0, (d, e) -> d[e.entity_id := unplugged(e)]),
           fold(on_device, en1, (d, e) -> d[key(e) := unplugged(e)]),
           fold(on_device, en2, (d, e) -> d[e.config_entry_id: {|e|} ~> {|unplugged(e)|}]),
           fold(on_device, en3, (d, e) -> d[e.device_id -= {|e|}][none += {|unplugged(e)|}]),
           fold(on_device, en4, (d, e) -> d[e.area_id: {|e|} ~> {|unplugged(e)|}]);
         if (en3[some(q.device)] ?? {||}) == {||} then
           dv0, dv1 := dv0 - q.device, match dv0[q.device] with none -> dv1 | some d -> dv1[d.area_id -= {|d|}]
       'by_entity_id':    out <~ {row: en0[q.entity_id]}
       'by_triple':       out <~ {id: match en1[key(q)] with none -> none | some e -> some(e.entity_id)}
       'by_config_entry': out <~ {ids: { e.entity_id | e <- set(en2[q.config_entry_id] ?? {||}) }}
       'by_device':       out <~ {ids: { e.entity_id | e <- set(en3[q.device_id] ?? {||}) }}
       'by_area':         out <~ {ids: { e.entity_id | e <- set(en4[q.area_id] ?? {||}) }}
       'target_area':
         out <~ {ids: { e.entity_id | e <- set(en4[q.area_id] ?? {||}) }
                      ∪ { e.entity_id | d <- set(dv1[q.area_id] ?? {||}), e <- set(en3[some(d.id)] ?? {||}), e.area_id == none }}
   where cf0 = config_entries.idx0, dvi = devices.idxi, eni = entities.idxi, key(e) = {domain: e.domain, platform: e.platform, unique_id: e.unique_id},
         moved(e) = {e with area_id: q.area_id}, cleared(e) = {e with area_id: none},
         unplugged(e) = {e with device_id: none}, of_entry = list(found ?? {||}),
         in_area = devices_in_area = on_device = list(found ?? {||}),
         of_device_entry = list({| e | e <- found ?? {||}, e.config_entry_id == q.config_entry_id |}),
         registered = match en1[key(q)] with none -> none | some e -> some(e.entity_id),
         rejection = as in the source, with
         taken = match en0[q.entity_id] with none -> false | some _ -> true,
         entry_missing = match q.config_entry_id with none -> false | some k -> !(match cf0[k] with none -> false | some _ -> true) *)
Definition target : command :=
  CLetMut (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil (Some entry_ty))))])]) "config_entries"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString [("domain", TString); ("id", TString)])])])) nil
  (CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil (Some device_ty))));
                               ("idx1", dict_fold Unranged "area_id" (EAtom (ANil (Some device_ty))))])])
    "devices"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString [("area_id", TOption TString); ("id", TString)]);
                                     ("idx1", dict_ty Unranged (TOption TString) [("area_id", TOption TString); ("id", TString)])])]))
    nil
  (CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["entity_id"] (EAtom (ANil row_t)));
                               ("idx1", uniq_fold triple (EAtom (ANil row_t)));
                               ("idx2", dict_fold Unranged "config_entry_id" (EAtom (ANil row_t)));
                               ("idx3", dict_fold Unranged "device_id" (EAtom (ANil row_t)));
                               ("idx4", dict_fold Unranged "area_id" (EAtom (ANil row_t)))])])
    "entities"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", uniq_ty (TRecord [("domain", TString); ("platform", TString); ("unique_id", TString)]) row_tl);
                                     ("idx2", dict_ty Unranged (TOption TString) row_tl);
                                     ("idx3", dict_ty Unranged (TOption TString) row_tl);
                                     ("idx4", dict_ty Unranged (TOption TString) row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add_config_entry"
          (CIf entry_key_guard
             (write_entries (ELet entry_idx "_acc" (ELet entry_of_query "_tup" (uniq_body ["id"] "_tup" "_acc")))) CSkip)
       (dispatch "remove_config_entry"
          (CSeq
             (shared_write (EBinop OLookup (idx_at "idx2") (EUnop OSome (field "entry_id"))) (EFold of_entry (idx_at "idx0") "_tup" "_acc" (uniq_remove_body ["entity_id"]))
                (EFold of_entry (idx_at "idx1") "_tup" "_acc" (uniq_remove_body triple))
                (EBinop ODelete (idx_at "idx2") (EUnop OSome (field "entry_id")))
                (remove_rows of_entry "idx3" "device_id") (remove_rows of_entry "idx4" "area_id"))
             (CIf (EBinop OEq (bucket "idx2" (EUnop OSome (field "entry_id"))) (EAtom (AEmptyBag None)))
                (write_entries (EBinop ODelete entry_idx (field "entry_id"))) CSkip))
       (dispatch "add_device"
          (CIf device_key_guard
             (write_devices (ELet (dev_at "idx0") "_acc" (ELet device_of_query "_tup" (uniq_body ["id"] "_tup" "_acc")))
                (ELet (dev_at "idx1") "_acc" (ELet device_of_query "_tup" (dict_body "area_id" "_tup" "_acc" "_b" None))))
             CSkip)
       (dispatch "move_device"
          (shared_write_devices (EBinop OLookup (dev_at "idx0") (field "device"))
             (EOptMatch (EBinop OLookup (dev_at "idx0") (field "device")) (dev_at "idx0") "_r"
                (ELet (dev_at "idx0") "_acc" (ELet (ELet (EVar "_r") "d" moved_device) "_tup" (uniq_body ["id"] "_tup" "_acc"))))
             (device_row (dict_update_body "area_id" "d" moved_device)))
       (dispatch "create"
          (CIf (EBinop OAnd (key_guard "idx0" ["entity_id"]) (EBinop OAnd (key_guard "idx1" triple) (EBinop OAnd fk_guard device_fk_guard)))
             (write (insert_into "idx0" (uniq_body ["entity_id"] "_tup" "_acc"))
                (insert_into "idx1" (uniq_body triple "_tup" "_acc"))
                (insert_into "idx2" (dict_body "config_entry_id" "_tup" "_acc" "_b" None))
                (insert_into "idx3" (dict_body "device_id" "_tup" "_acc" "_b" None))
                (insert_into "idx4" (dict_body "area_id" "_tup" "_acc" "_b" None)))
             (CAssign "out" (EBinop OCons rejected_t (ELoc "out"))))
       (dispatch "update"
          (shared_write (EBinop OLookup (idx_at "idx0") (field "entity_id")) (update_into "idx0" ["entity_id"]) (update_into "idx1" triple)
             (by_id_row "idx2" (same_bucket_body "config_entry_id" "e" moved))
             (by_id_row "idx3" (same_bucket_body "device_id" "e" moved))
             (by_id_row "idx4" (dict_update_body "area_id" "e" moved)))
       (dispatch "remove"
          (shared_write (EBinop OLookup (idx_at "idx0") (field "entity_id")) delete_id delete_triple (by_id_row "idx2" (dict_remove_body "config_entry_id" "_tup" "_acc" "_b"))
             (by_id_row "idx3" (dict_remove_body "device_id" "_tup" "_acc" "_b"))
             (by_id_row "idx4" (dict_remove_body "area_id" "_tup" "_acc" "_b")))
       (dispatch "area_removed"
          (CSeq
             (shared_write_devices (EBinop OLookup (dev_at "idx1") (field "area_id")) (EFold devices_in_area (dev_at "idx0") "_tup" "_acc" (uniq_insert_body ["id"] "d" cleared_device_t))
                (EFold devices_in_area (dev_at "idx1") "_tup" "_acc" (dict_update_body "area_id" "d" cleared_device_t)))
             (shared_write (EBinop OLookup (idx_at "idx4") (field "area_id")) (clear_rows in_area cleared "idx0" ["entity_id"]) (clear_rows in_area cleared "idx1" triple)
                (EFold in_area (idx_at "idx2") "_tup" "_acc" (same_bucket_body "config_entry_id" "e" cleared))
                (EFold in_area (idx_at "idx3") "_tup" "_acc" (same_bucket_body "device_id" "e" cleared))
                (update_rows in_area "idx4" "area_id" cleared)))
       (dispatch "device_removed"
          (CSeq
             (shared_write (EBinop OLookup (idx_at "idx3") the_device) (EFold of_device_entry (idx_at "idx0") "_tup" "_acc" (uniq_remove_body ["entity_id"]))
                (EFold of_device_entry (idx_at "idx1") "_tup" "_acc" (uniq_remove_body triple))
                (remove_rows of_device_entry "idx2" "config_entry_id") (remove_rows of_device_entry "idx3" "device_id")
                (remove_rows of_device_entry "idx4" "area_id"))
             (CSeq
                (shared_write (EBinop OLookup (idx_at "idx3") the_device) (clear_rows on_device unplugged "idx0" ["entity_id"]) (clear_rows on_device unplugged "idx1" triple)
                   (EFold on_device (idx_at "idx2") "_tup" "_acc" (same_bucket_body "config_entry_id" "e" unplugged))
                   (update_rows on_device "idx3" "device_id" unplugged)
                   (EFold on_device (idx_at "idx4") "_tup" "_acc" (same_bucket_body "area_id" "e" unplugged)))
                (CIf (EBinop OEq (bucket "idx3" the_device) (EAtom (AEmptyBag None)))
                   (write_devices (EBinop ODelete (dev_at "idx0") (field "device"))
                      (device_row (dict_remove_body "area_id" "_tup" "_acc" "_b")))
                   CSkip)))
       (dispatch "by_entity_id" (emitted "row" (EBinop OLookup (idx_at "idx0") (field "entity_id")))
       (dispatch "by_triple"
          (emitted "id"
             (EOptMatch (EBinop OLookup (idx_at "idx1") (key_at triple (EVar "q"))) (EAtom (ANone (Some TString))) "e"
                (EUnop OSome (EAccess (EVar "e") "entity_id"))))
       (dispatch "by_config_entry" (emitted "ids" (ids_in "idx2" "config_entry_id"))
       (dispatch "by_device" (emitted "ids" (ids_in "idx3" "device_id"))
       (dispatch "by_area" (emitted "ids" (ids_in "idx4" "area_id"))
       (dispatch "target_area" (emitted "ids" targets_t)
          CSkip)))))))))))))))))).

Example compiled : compile_anno Gstore Genv annotated = Success target.
Proof. reflexivity. Qed.

Definition locals := SortedListString.map value.

#[local] Instance tenv_ok : map.ok tenv := SortedListString.ok type.

#[local] Instance locals_ok : map.ok locals := SortedListString.ok value.

Theorem target_sound :
  well_typed Gstore Genv target /\
    forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
      interp_command store env target = interp_command store env (elab nil source).
Proof.
  apply (compile_anno_sound Gstore Genv annotated); [ | | exact compiled ];
    repeat apply tenv_wf_step; try apply tenv_wf_empty; apply type_wf_comp_sound; reflexivity.
Qed.

(* A run: a create of a registered triple answers the entity registered under it, and one of a taken entity
   id, a missing config entry or a missing device an error; a duplicate device is rejected; an area's targets
   are its entities and the entities with no area of devices in it, and follow a device as it moves; clearing
   an area moves its devices and entities to no area, leaving it no targets; removing a config entry removes its entities, after which an entity
   of that entry is rejected; removing a device removes its entity of the device's config entry, leaves its
   entity of no config entry without a device, and removes the device, after which an entity of it is
   rejected *)
Definition no_query :=
  [("area_id", vnone); ("config_entry_id", vnone); ("device", vstr ""); ("device_id", vnone); ("domain", vstr "");
   ("entity_id", vstr ""); ("entry_domain", vstr ""); ("entry_id", vstr ""); ("platform", vstr ""); ("unique_id", vstr "")].

Definition q (op : string) (fs : list (string * value)) :=
  vrec (("op", vstr op) :: fs ++ filter (fun f => negb (existsb (fun g => String.eqb (fst f) (fst g)) fs)) no_query).

Definition ent_fields (eid dom plat uid : string) (entry dev area : value) :=
  [("area_id", area); ("config_entry_id", entry); ("device_id", dev); ("domain", vstr dom); ("entity_id", vstr eid);
   ("platform", vstr plat); ("unique_id", vstr uid)].

Definition create (eid dom plat uid : string) (entry dev area : value) := q "create" (ent_fields eid dom plat uid entry dev area).

Definition ent (eid dom plat uid : string) (entry dev area : value) := vrec (ent_fields eid dom plat uid entry dev area).

Definition add_device (d : string) (area : value) := q "add_device" [("device", vstr d); ("area_id", area)].

Definition targets_of (area : string) := q "target_area" [("area_id", vsome area)].

Definition run_queries :=
  [ q "add_config_entry" [("entry_id", vstr "e1"); ("entry_domain", vstr "hue")];
    add_device "d1" (vsome "kitchen"); add_device "d2" (vsome "bedroom"); add_device "d1" (vsome "garage");
    create "light.a" "light" "hue" "u1" (vsome "e1") (vsome "d1") (vsome "kitchen");
    create "light.b" "light" "hue" "u2" (vsome "e1") (vsome "d1") (vsome "kitchen");
    create "light.c" "light" "hue" "u1" (vsome "e1") vnone vnone;
    create "sensor.x" "sensor" "zha" "z1" (vsome "e9") vnone vnone;
    create "sensor.y" "sensor" "zha" "z1" vnone vnone (vsome "kitchen");
    create "sensor.y" "sensor" "zha" "z2" vnone vnone vnone;
    create "fan.e" "fan" "zha" "f1" vnone (vsome "d9") vnone;
    create "lamp.f" "light" "zha" "l1" vnone (vsome "d1") vnone;
    create "lamp.g" "light" "zha" "l2" vnone (vsome "d2") vnone;
    q "by_triple" [("domain", vstr "light"); ("platform", vstr "hue"); ("unique_id", vstr "u1")];
    q "by_area" [("area_id", vsome "kitchen")];
    targets_of "kitchen"; targets_of "bedroom";
    q "move_device" [("device", vstr "d2"); ("area_id", vsome "kitchen")];
    q "remove" [("entity_id", vstr "lamp.f")];
    targets_of "kitchen";
    q "update" [("entity_id", vstr "light.b"); ("area_id", vsome "bedroom")];
    targets_of "bedroom";
    q "area_removed" [("area_id", vsome "kitchen")];
    targets_of "kitchen";
    q "by_area" [("area_id", vnone)];
    q "by_area" [("area_id", vsome "bedroom")];
    q "remove_config_entry" [("entry_id", vstr "e1")];
    q "by_device" [("device_id", vsome "d1")];
    q "by_entity_id" [("entity_id", vstr "sensor.y")];
    q "by_entity_id" [("entity_id", vstr "light.a")];
    q "by_triple" [("domain", vstr "light"); ("platform", vstr "hue"); ("unique_id", vstr "u1")];
    create "light.d" "light" "hue" "u4" (vsome "e1") vnone vnone;
    q "by_config_entry" [("config_entry_id", vsome "e1")];
    q "add_config_entry" [("entry_id", vstr "e2"); ("entry_domain", vstr "zwave")];
    add_device "d3" vnone;
    create "switch.p" "switch" "zwave" "p1" (vsome "e2") (vsome "d3") vnone;
    create "switch.q" "switch" "zwave" "q1" vnone (vsome "d3") (vsome "hall");
    create "switch.r" "switch" "zwave" "r1" (vsome "e2") (vsome "d2") vnone;
    q "device_removed" [("device", vstr "d3"); ("config_entry_id", vsome "e2")];
    q "by_device" [("device_id", vsome "d3")];
    q "by_device" [("device_id", vnone)];
    q "by_entity_id" [("entity_id", vstr "switch.p")];
    q "by_config_entry" [("config_entry_id", vsome "e2")];
    create "fan.h" "fan" "zwave" "h1" vnone (vsome "d3") vnone;
    targets_of "hall" ].

Definition ans := vanswer [("error", vnone); ("id", vnone); ("ids", vset []); ("row", vnone)].

Definition ids (l : list string) := ans "ids" (vset (List.map vstr l)).

Definition error (msg : string) := ans "error" (vsome msg).

Definition expected :=
  [ ans "id" (vsome "light.a");
    error "Can't link entity to unknown config entry e9";
    error "Entity with this ID is already registered";
    error "Device d9 does not exist";
    ans "id" (vsome "light.a");
    ids ["light.a"; "light.b"; "sensor.y"];
    ids ["light.a"; "light.b"; "sensor.y"; "lamp.f"];
    ids ["lamp.g"];
    ids ["light.a"; "light.b"; "sensor.y"; "lamp.g"];
    ids ["light.b"];
    ids [];
    ids ["light.a"; "sensor.y"; "lamp.g"];
    ids ["light.b"];
    ids [];
    ans "row" (VOption (Some (ent "sensor.y" "sensor" "zha" "z1" vnone vnone vnone)));
    ans "row" vnone;
    ans "id" vnone;
    error "Can't link entity to unknown config entry e1";
    ids [];
    ids [];
    ids ["sensor.y"; "switch.q"];
    ans "row" vnone;
    ids ["switch.r"];
    error "Device d3 does not exist";
    ids ["switch.q"] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
