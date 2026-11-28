(* Inspired by: home-assistant/core homeassistant/helpers/target.py:289 @ e751cd2b; the indexes at
     helpers/device_registry.py:1529 and helpers/entity_registry.py:1074, :1121
   Motivation: a service call that targets an area acts on the entities in it: those whose own area is it,
     and, through each device in the area (device_registry.py:4736), that device's entities with no area of
     their own (target.py:289-315). The device registry keeps an index from each area to its devices, and
     the entity registry indexes from each device and each area to their entities, all maintained by hand
     on every write. Writes are the creation of a device (device_registry.py:2287) and its move to another
     area (:3713), and the creation of an entity (entity_registry.py:1443), whose device must exist (:1189),
     its move to another area (:2045) and its removal (:1651). Here devices are keyed by id, entities by
     entity id, and an entity's device, if set, is declared a foreign key. Child devices, floors, labels,
     hidden entities and entity categories are left out.
   Patterns: unique-key check on insert; foreign-key check on insert; group lookup by an attribute; join
     through a foreign key; update by a unique attribute; update of referenced rows; delete by a unique
     attribute; several indexes on one table; table replaced by its indexes.
   Expected: the read is the union of the area's bucket in the entity index by area with, for each device
     in the area's bucket in the device index by area, the device's bucket in the entity index by device;
     the key and device checks are probes, moving a device needs no foreign-key check, every write
     maintains the indexes incrementally, and both lists are erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.Cleanup
  fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition device_tl := [("area_id", TOption TString); ("id", TString)].

Definition device_ty := TRecord device_tl.

Definition entity_tl := [("area_id", TOption TString); ("device_id", TOption TString); ("entity_id", TString)].

Definition entity_ty := TRecord entity_tl.

Definition query_ty :=
  TRecord [("area_id", TOption TString); ("device", TString); ("device_id", TOption TString); ("entity_id", TString);
           ("op", TString)].

Definition Gstore : tenv := map.put map.empty "out" (TList (TSet TString)).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition attr (x a : string) := EAccess (EVar x) a.

Definition device_of_query := ERecord [("area_id", field "area_id"); ("id", field "device")].

Definition entity_of_query :=
  ERecord [("area_id", field "area_id"); ("device_id", field "device_id"); ("entity_id", field "entity_id")].

Definition moved_device := ERecord [("area_id", field "area_id"); ("id", attr "d" "id")].

Definition moved_entity :=
  ERecord [("area_id", field "area_id"); ("device_id", attr "e" "device_id"); ("entity_id", attr "e" "entity_id")].

Definition update_by (tbl x key : string) (k new : expr) :=
  EFlatmap LikeList (ELoc tbl) x (EBinop OCons (EIf (EBinop OEq (attr x key) k) new (EVar x)) (EAtom (ANil None))).

Definition in_area := EBinop OEq (attr "e" "area_id") (field "area_id").

Definition by_device := EBinop OEq (attr "e" "device_id") (EUnop OSome (attr "d" "id")).

Definition no_area (t : option type) := EBinop OEq (attr "e" "area_id") (EAtom (ANone t)).

Definition ret (e : expr) := EBinop OCons e (EAtom (ANil None)).

Definition direct :=
  EFlatmap LikeList (flatmap_filter_list (ELoc "entities") "e" in_area "e" None None) "e" (ret (attr "e" "entity_id")).

Definition through_devices :=
  EFlatmap LikeList
    (flatmap_filter_list (ELoc "devices") "d" (EBinop OEq (attr "d" "area_id") (field "area_id")) "d" None None) "d"
    (EFlatmap LikeList (flatmap_filter_list (ELoc "entities") "e" by_device "e" None None) "e"
       (EIf (no_area None) (ret (attr "e" "entity_id")) (EAtom (ANil None)))).

(* table devices : list {area_id: option string, id: string} where unique(id) in
   table entities : list {area_id: option string, device_id: option string, entity_id: string}
     where unique(entity_id), device_id -> devices.id in
   for q in queries:
     switch q.op:
       "add_device":    devices := {area_id: q.area_id, id: q.device} :: devices
       "move_device":   devices := [if d.id == q.device then {area_id: q.area_id, id: d.id} else d | d <- devices]
       "add_entity":    entities := q{area_id, device_id, entity_id} :: entities
       "move_entity":   entities := [if e.entity_id == q.entity_id then {e with area_id: q.area_id} else e | e <- entities]
       "remove_entity": entities := [e | e <- entities, e.entity_id != q.entity_id]
       "in_area":
         out <- set([e.entity_id | e <- [e | e <- entities, e.area_id == q.area_id]])
                ∪ set([e.entity_id | d <- [d | d <- devices, d.area_id == q.area_id],
                                     e <- [e | e <- entities, e.device_id == some(d.id)], e.area_id == none]) *)
Definition source : scommand :=
  SLetConstrained "devices" device_ty [("_r", unique_cond "devices" ["id"] device_ty)]
  (SLetConstrained "entities" entity_ty
    [("_r", unique_cond "entities" ["entity_id"] entity_ty);
     ("_r", foreign_key_cond "devices" "id" "device_id")]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add_device") (SAssign "devices" (EBinop OCons device_of_query (ELoc "devices")) SSkip)
       (SIf (op_is "move_device") (SAssign "devices" (update_by "devices" "d" "id" (field "device") moved_device) SSkip)
       (SIf (op_is "add_entity") (SAssign "entities" (EBinop OCons entity_of_query (ELoc "entities")) SSkip)
       (SIf (op_is "move_entity")
          (SAssign "entities" (update_by "entities" "e" "entity_id" (field "entity_id") moved_entity) SSkip)
       (SIf (op_is "remove_entity")
          (SAssign "entities"
             (flatmap_filter_list (ELoc "entities") "e" (EUnop ONot (EBinop OEq (attr "e" "entity_id") (field "entity_id")))
                "e" None None) SSkip)
       (SIf (op_is "in_area")
          (SAssign "out"
             (EBinop OCons (EBinop OSetUnion (EUnop OSetOfList direct) (EUnop OSetOfList through_devices)) (ELoc "out"))
             SSkip)
          SSkip)))))))).

Definition rules : list rule :=
  [ Guard; CreateIdxs "devices" [UniqIdx ["id"]; DictIdx "area_id"];
    CreateIdxs "entities" [UniqIdx ["entity_id"]; DictIdx "device_id"; DictIdx "area_id"];
    UniqUpdate; FoldCons; UniqDelete; DictRemove; DictUpdate; AnnotateCollection; PushDownCollection; SetFilterBag; UniqLookup;
    DictLookup; UniqRead; DictRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("devices", "tbl"); ("entities", "tbl")] |}.

Definition dev (tag : string) := EAccess (EAccess (ELoc "devices") "idx") tag.

Definition ent (tag : string) := EAccess (EAccess (ELoc "entities") "idx") tag.

Definition probe (idx k : expr) :=
  EOptMatch (EBinop OLookup idx k) (EAtom (AEmptyBag None)) "_r" (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition bucket (idx k : expr) := EOptMatch (EBinop OLookup idx k) (EAtom (AEmptyBag None)) "_b" (EVar "_b").

Definition key_guard (idx row : expr) (key : string) :=
  ELet row "_pk_row" (EBinop OEq (probe idx (EAccess (EVar "_pk_row") key)) (EAtom (AEmptyBag None))).

Definition device_guard :=
  ELet entity_of_query "_r"
    (EOptMatch (EAccess (EVar "_r") "device_id") (EAtom (ABool true)) "_k"
       (EUnop ONot (EBinop OEq (probe (dev "idx0") (EVar "_k")) (EAtom (AEmptyBag None))))).

Definition insert_into (idx row body : expr) := ELet idx "_acc" (ELet row "_tup" body).

Definition update_into (idx k : expr) (x key : string) (new : expr) :=
  EOptMatch (EBinop OLookup idx k) idx "_r" (ELet idx "_acc" (ELet (ELet (EVar "_r") x new) "_tup" (uniq_body [key] "_tup" "_acc"))).

Definition by_key_row (key_idx k idx body : expr) := EOptMatch (EBinop OLookup key_idx k) idx "_tup" (ELet idx "_acc" body).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write_devices (i0 i1 : expr) := CAssign "devices" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1)])]).

Definition write_entities (i0 i1 i2 : expr) :=
  CAssign "entities" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2)])]).

Definition entity_row k := by_key_row (ent "idx0") (field "entity_id") (ent k).

Definition device_row k := by_key_row (dev "idx0") (field "device") (dev k).

(* let mut devices = {idx0 = unique_index(id), idx1 = bag_index(area_id)} in
   let mut entities = {idx0 = unique_index(entity_id), idx1 = bag_index(device_id), idx2 = bag_index(area_id)} in
   for q in queries:
     switch q.op:
       "add_device":
         if bag(dv0[q.device]) == {||} then
           let r = {area_id: q.area_id, id: q.device} in dv0, dv1 := dv0[r.id := r], dv1[r.area_id += {|r|}]
       "move_device":
         dv0, dv1 :=
           match dv0[q.device] with none -> dv0 | some d -> dv0[d.id := {area_id: q.area_id, id: d.id}],
           match dv0[q.device] with
           | none -> dv1
           | some d -> dv1[d.area_id -= {|d|}][q.area_id += {|{area_id: q.area_id, id: d.id}|}]
       "add_entity":
         if bag(en0[q.entity_id]) == {||} && (match q.device_id with none -> true | some k -> bag(dv0[k]) != {||}) then
           let r = q{area_id, device_id, entity_id} in
           en0, en1, en2 := en0[r.entity_id := r], en1[r.device_id += {|r|}], en2[r.area_id += {|r|}]
       "move_entity":
         en0, en1, en2 :=
           match en0[q.entity_id] with none -> en0 | some e -> en0[e.entity_id := moved(e)],
           match en0[q.entity_id] with none -> en1 | some e -> en1[e.device_id: {|e|} ~> {|moved(e)|}],
           match en0[q.entity_id] with none -> en2 | some e -> en2[e.area_id -= {|e|}][q.area_id += {|moved(e)|}]
       "remove_entity":
         en0, en1, en2 :=
           en0 - q.entity_id,
           match en0[q.entity_id] with none -> en1 | some e -> en1[e.device_id -= {|e|}],
           match en0[q.entity_id] with none -> en2 | some e -> en2[e.area_id -= {|e|}]
       "in_area":
         out <- { e.entity_id | e <- set(en2[q.area_id] ?? {||}) }
                ∪ { e.entity_id | d <- set(dv1[q.area_id] ?? {||}), e <- set(en1[some(d.id)] ?? {||}), e.area_id == none }
   where dvi = devices.idxi, eni = entities.idxi, moved(e) = {e with area_id: q.area_id} *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil (Some device_ty))));
                               ("idx1", dict_fold Unranged "area_id" (EAtom (ANil (Some device_ty))))])])
    "devices"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString device_tl); ("idx1", dict_ty Unranged (TOption TString) device_tl)])]))
    nil
  (CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["entity_id"] (EAtom (ANil (Some entity_ty))));
                               ("idx1", dict_fold Unranged "device_id" (EAtom (ANil (Some entity_ty))));
                               ("idx2", dict_fold Unranged "area_id" (EAtom (ANil (Some entity_ty))))])])
    "entities"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString entity_tl);
                                     ("idx1", dict_ty Unranged (TOption TString) entity_tl);
                                     ("idx2", dict_ty Unranged (TOption TString) entity_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add_device"
          (CIf (key_guard (dev "idx0") device_of_query "id")
             (write_devices (insert_into (dev "idx0") device_of_query (uniq_body ["id"] "_tup" "_acc"))
                (insert_into (dev "idx1") device_of_query (dict_body "area_id" "_tup" "_acc" "_b" None)))
             CSkip)
       (dispatch "move_device"
          (write_devices (update_into (dev "idx0") (field "device") "d" "id" moved_device)
             (device_row "idx1" (dict_update_body "area_id" "d" moved_device)))
       (dispatch "add_entity"
          (CIf (EBinop OAnd (key_guard (ent "idx0") entity_of_query "entity_id") device_guard)
             (write_entities (insert_into (ent "idx0") entity_of_query (uniq_body ["entity_id"] "_tup" "_acc"))
                (insert_into (ent "idx1") entity_of_query (dict_body "device_id" "_tup" "_acc" "_b" None))
                (insert_into (ent "idx2") entity_of_query (dict_body "area_id" "_tup" "_acc" "_b" None)))
             CSkip)
       (dispatch "move_entity"
          (write_entities (update_into (ent "idx0") (field "entity_id") "e" "entity_id" moved_entity)
             (entity_row "idx1" (same_bucket_body "device_id" "e" moved_entity))
             (entity_row "idx2" (dict_update_body "area_id" "e" moved_entity)))
       (dispatch "remove_entity"
          (write_entities (EBinop ODelete (ent "idx0") (field "entity_id"))
             (entity_row "idx1" (dict_remove_body "device_id" "_tup" "_acc" "_b"))
             (entity_row "idx2" (dict_remove_body "area_id" "_tup" "_acc" "_b")))
       (dispatch "in_area"
          (CAssign "out"
             (EBinop OCons
                (EBinop OSetUnion
                   (flatmap_proj_set (EUnop OSetOfBag (bucket (ent "idx2") (field "area_id"))) "e" (attr "e" "entity_id")
                      (Some TString))
                   (EFlatmap LikeSet (EUnop OSetOfBag (bucket (dev "idx1") (field "area_id"))) "d"
                      (EFlatmap LikeSet (EUnop OSetOfBag (bucket (ent "idx1") (EUnop OSome (attr "d" "id")))) "e"
                         (EIf (no_area (Some TString)) (EBinop OSetInsert (EAtom (AEmptySet (Some TString))) (attr "e" "entity_id"))
                            (EAtom (AEmptySet (Some TString)))))))
                (ELoc "out")))
          CSkip)))))))).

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
    apply tenv_wf_step; try apply tenv_wf_empty; apply type_wf_comp_sound; reflexivity.
Qed.

(* A run: an entity in an area is found directly, one without an area through its device, and one whose own
   area differs from its device's is not; moving a device moves its entities without an area; a duplicate
   device, a duplicate entity and an entity of a missing device are rejected; moving a missing device
   changes nothing *)
Definition q (op : string) (area : value) (device : string) (device_id : value) (entity_id : string) :=
  vrec [("area_id", area); ("device", vstr device); ("device_id", device_id); ("entity_id", vstr entity_id); ("op", vstr op)].

Definition add_device (id : string) (area : value) := q "add_device" area id vnone "".

Definition move_device (id : string) (area : value) := q "move_device" area id vnone "".

Definition add_entity (id : string) (device area : value) := q "add_entity" area "" device id.

Definition move_entity (id : string) (area : value) := q "move_entity" area "" vnone id.

Definition remove_entity (id : string) := q "remove_entity" vnone "" vnone id.

Definition targets (area : string) := q "in_area" (vsome area) "" vnone "".

Definition run_queries :=
  [ add_device "d1" (vsome "kitchen"); add_device "d2" (vsome "bedroom"); add_device "d3" vnone;
    add_device "d1" (vsome "garage");
    add_entity "light.a" (vsome "d1") vnone; add_entity "light.b" (vsome "d1") (vsome "bedroom");
    add_entity "sensor.c" vnone (vsome "kitchen"); add_entity "switch.d" (vsome "d2") vnone;
    add_entity "fan.e" (vsome "d9") vnone; add_entity "light.a" vnone (vsome "garage");
    targets "kitchen"; targets "bedroom";
    move_device "d2" (vsome "kitchen"); targets "kitchen"; targets "bedroom";
    move_entity "light.a" (vsome "bedroom"); targets "kitchen"; targets "bedroom";
    remove_entity "sensor.c"; targets "kitchen";
    move_device "d9" (vsome "kitchen"); add_entity "fan.e" (vsome "d3") vnone; targets "garage" ].

Definition expected :=
  [ vset [vstr "light.a"; vstr "sensor.c"]; vset [vstr "light.b"; vstr "switch.d"];
    vset [vstr "light.a"; vstr "sensor.c"; vstr "switch.d"]; vset [vstr "light.b"];
    vset [vstr "sensor.c"; vstr "switch.d"]; vset [vstr "light.a"; vstr "light.b"];
    vset [vstr "switch.d"]; vset [] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
