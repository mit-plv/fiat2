(* Inspired by: home-assistant/core homeassistant/helpers/area_registry.py:169 @ e751cd2b; the write hooks at
     helpers/registry.py:38, :61 and the name index at helpers/normalized_name_base_registry.py:48
   Motivation: the registry of the areas (rooms) of a home, read by id, by name and by floor, and changed as
     areas are created, renamed, moved between floors or deleted, and as floors are removed. The original keeps
     ids unique by construction and checks that names are unique on create and on update, raising an error
     that names the name in use; here both are declared unique attributes, and a create or update that would
     duplicate a name answers the original's error message.
   Patterns: unique-key check on insert; unique-key check on update; rejection with a reason; point lookup by a
     unique attribute; group lookup by an attribute; update by a unique attribute; update by an attribute;
     delete by a unique attribute; several indexes on one table; table replaced by its indexes.
   Expected: every key check and lookup is an index probe, the one giving the name in use too, every write
     maintains all three indexes incrementally, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.FlatmapForms fiat2.index.ShareLookup fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("floor", TOption TString); ("id", TString); ("name", TString)].

Definition query_ty := TRecord [("floor", TOption TString); ("id", TString); ("name", TString); ("op", TString)].

Definition answer_ty := TRecord [("error", TOption TString); ("ids", TSet TString); ("row", TOption row_ty)].

Definition answer_fields :=
  [("error", EAtom (ANone (Some TString))); ("ids", EAtom (AEmptySet (Some TString))); ("row", EAtom (ANone (Some row_ty)))].

Definition Gstore : tenv := map.put map.empty "out" (TList answer_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("floor", field "floor"); ("id", field "id"); ("name", field "name")].

Definition attr_is (attr : string) (k : expr) := EBinop OEq (EAccess (EVar "a") attr) k.

Definition by_attr (attr : string) (k : expr) := flatmap_filter_list (ELoc "areas") "a" (attr_is attr k) "a" None None.

Definition the (l : expr) := EFold l (EAtom (ANone None)) "a" "found" (EUnop OSome (EVar "a")).

Definition ids_where (p : expr) :=
  EUnop OSetOfList (EFlatmap LikeList (ELoc "areas") "a" (EIf p (EBinop OCons (EAccess (EVar "a") "id") (EAtom (ANil None))) (EAtom (ANil None)))).

Definition remove (l : expr) (t : option type) (id : expr) :=
  flatmap_filter_list l "a" (EUnop ONot (attr_is "id" id)) "a" t t.

Definition updated (floor name : expr) := ERecord [("floor", floor); ("id", EAccess (EVar "a") "id"); ("name", name)].

Definition update_where (l : expr) (t : option type) (attr : string) (k floor name : expr) :=
  EFlatmap LikeList l "a"
    (EBinop OCons
       (EIf (attr_is attr k) (updated floor name) (EVar "a"))
       (EAtom (ANil t))).

Definition emit (f : string) (e : expr) := SAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")) SSkip.

Definition str (s : string) := EAtom (AString s).

Definition holder := EFold (by_attr "name" (field "name")) (EAtom (ANone (Some row_ty))) "a" "found" (EUnop OSome (EVar "a")).

Definition name_in_use (holder : expr) :=
  EBinop OConcatString (str "The name ")
    (EBinop OConcatString (field "name")
       (EBinop OConcatString (str " (")
          (EBinop OConcatString (EOptMatch holder (str "") "a" (EAccess (EVar "a") "name")) (str ") is already in use")))).

Definition name_taken (holder : expr) := EOptMatch holder (EAtom (ABool false)) "_" (EAtom (ABool true)).

(* table areas : list {floor: option string, id: string, name: string} where unique(id), unique(name) in
   for q in queries:
     switch q.op:
       'create':
         areas := q{floor, id, name} :: areas
         otherwise if name_taken then out <~ {error: some(name_in_use)}
       'delete':        areas := [a | a <- areas, a.id != q.id]
       'update':
         areas := [if a.id == q.id then {floor: q.floor, id: a.id, name: q.name} else a | a <- areas]
         otherwise out <~ {error: some(name_in_use)}
       'floor_removed': areas := [if a.floor == q.floor then {floor: none, id: a.id, name: a.name} else a | a <- areas]
       'by_id':         out <~ {row: fold([a | a <- areas, a.id == q.id], none, (found, a) -> some(a))}
       'by_name':       out <~ {row: fold([a | a <- areas, a.name == q.name], none, (found, a) -> some(a))}
       'by_floor':      out <~ {ids: set([a.id | a <- areas, a.floor == q.floor])}
   where holder = fold([a | a <- areas, a.name == q.name], none, (found, a) -> some(a)),
         name_taken = match holder with none -> false | some _ -> true,
         name_in_use = 'The name ' ++ q.name ++ ' (' ++ (match holder with none -> '' | some a -> a.name) ++ ') is already in use' *)
Definition source : scommand :=
  SLetConstrained "areas" row_ty
    [("_r", unique_cond "areas" ["id"] row_ty);
     ("_r", unique_cond "areas" ["name"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "create")
          (SAssign "areas" (EBinop OCons row_of_query (ELoc "areas"))
             (SIf (name_taken holder) (emit "error" (EUnop OSome (name_in_use holder))) SSkip))
       (SIf (op_is "delete") (SAssign "areas" (remove (ELoc "areas") None (field "id")) SSkip)
       (SIf (op_is "update")
          (SAssign "areas" (update_where (ELoc "areas") None "id" (field "id") (field "floor") (field "name"))
             (emit "error" (EUnop OSome (name_in_use holder))))
       (SIf (op_is "floor_removed")
          (SAssign "areas"
             (update_where (ELoc "areas") None "floor" (field "floor") (EAtom (ANone None))
                (EAccess (EVar "a") "name")) SSkip)
       (SIf (op_is "by_id") (emit "row" (the (by_attr "id" (field "id"))))
       (SIf (op_is "by_name") (emit "row" (the (by_attr "name" (field "name"))))
       (SIf (op_is "by_floor") (emit "ids" (ids_where (attr_is "floor" (field "floor"))))
          SSkip)))))))).

Definition annotated :=
  {| program := source;
     indexes := [("areas", [UniqIdx ["id"]; UniqIdx ["name"]; DictIdx "floor"])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "areas") "idx") tag.

Definition probe (tag : string) (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AEmptyBag None)) "_r"
    (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition on_floor := EOptMatch (EBinop OLookup (idx_at "idx2") (field "floor")) (EAtom (AEmptyBag None)) "_b" (EVar "_b").

Definition key_guard (tag attr : string) :=
  ELet row_of_query "_pk_row" (EBinop OEq (probe tag (EAccess (EVar "_pk_row") attr)) (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition row_t := Some row_ty.

Definition row_tl := [("floor", TOption TString); ("id", TString); ("name", TString)].

Definition renamed := updated (field "floor") (field "name").

Definition cleared := updated (EAtom (ANone (Some TString))) (EAccess (EVar "a") "name").

Definition name_free :=
  EBinop OEq
    (EFlatmap LikeBag (probe "idx0" (field "id")) "a"
       (flatmap_filter_bag (probe "idx1" (EAccess renamed "name")) "_pk_scan"
          (EUnop ONot (EBinop OEq (EAccess (EVar "_pk_scan") "id") (field "id"))) "_pk_scan" None None))
    (EAtom (AEmptyBag None)).

Definition delete_id := EBinop ODelete (idx_at "idx0") (field "id").

Definition delete_name :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx1") "_r"
    (EBinop ODelete (idx_at "idx1") (EAccess (EVar "_r") "name")).

Definition update_into (tag attr : string) (deleted : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at tag) "_r"
    (ELet deleted "_acc" (ELet (ELet (EVar "_r") "a" renamed) "_tup" (uniq_body [attr] "_tup" "_acc"))).

Definition clear_floor (tag attr : string) :=
  EFold (ESort LikeBag on_floor) (idx_at tag) "_tup" "_acc" (uniq_insert_body [attr] "a" cleared).

Definition by_id_row (body : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx2") "_tup" (ELet (idx_at "idx2") "_acc" body).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition holder_t := EBinop OLookup (idx_at "idx1") (field "name").

Definition write (i0 i1 i2 : expr) :=
  CAssign "areas" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2)])]).


(* A write whose lookup s the cleanup makes once, as _found *)
Definition shared_write (s : expr) (i0 i1 i2 : expr) := CAssign "areas" (shared_idxs s "_found" [("idx0", i0); ("idx1", i1); ("idx2", i2)]).

(* let mut areas = {idx0 = unique_index(id), idx1 = unique_index(name), idx2 = bag_index(floor)} in
   for q in queries:
     switch q.op:
       'create':
         if bag(idx0[q.id]) == {||} && bag(idx1[q.name]) == {||} then
           let r = q{floor, id, name} in
           idx0, idx1, idx2 := idx0[r.id := r], idx1[r.name := r], idx2[r.floor += {|r|}]
         else if name_taken then out <~ {error: some(name_in_use)}
       'delete':
         let found = idx0[q.id] in
         idx0, idx1, idx2 :=
           idx0 - q.id,
           match found with none -> idx1 | some a -> idx1 - a.name,
           match found with none -> idx2 | some a -> idx2[a.floor -= {|a|}]
       'update':
         if {| s | a <- bag(idx0[q.id]), s <- bag(idx1[q.name]), s.id != q.id |} == {||} then
           let found = idx0[q.id] in
           idx0, idx1, idx2 :=
             match found with none -> idx0 | some a -> idx0[a.id := renamed(a)],
             match found with none -> idx1 | some a -> (idx1 - a.name)[q.name := renamed(a)],
             match found with none -> idx2 | some a -> idx2[a.floor -= {|a|}][q.floor += {|renamed(a)|}]
         else out <~ {error: some(name_in_use)}
       'floor_removed':
         let found = idx2[q.floor] in
         idx0, idx1, idx2 :=
           fold(list(found ?? {||}), idx0, (d, a) -> d[a.id := cleared(a)]),
           fold(list(found ?? {||}), idx1, (d, a) -> d[a.name := cleared(a)]),
           fold(list(found ?? {||}), idx2, (d, a) -> d[a.floor -= {|a|}][none += {|cleared(a)|}])
       'by_id':    out <~ {row: idx0[q.id]}
       'by_name':  out <~ {row: idx1[q.name]}
       'by_floor': out <~ {ids: { a.id | a <- set(idx2[q.floor] ?? {||}) }}
   where renamed(a) = {floor: q.floor, id: a.id, name: q.name}, cleared(a) = {floor: none, id: a.id, name: a.name},
         on_floor = list(idx2[q.floor] ?? {||}), name_taken and name_in_use = as in the source, with holder = idx1[q.name] *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t)));
                               ("idx1", uniq_fold ["name"] (EAtom (ANil row_t)));
                               ("idx2", dict_fold Unranged "floor" (EAtom (ANil row_t)))])])
    "areas"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", uniq_ty TString row_tl);
                                     ("idx2", dict_ty Unranged (TOption TString) row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "create"
          (CIf (EBinop OAnd (key_guard "idx0" "id") (key_guard "idx1" "name"))
             (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc"))
                (insert_into "idx1" (uniq_body ["name"] "_tup" "_acc"))
                (insert_into "idx2" (dict_body "floor" "_tup" "_acc" "_b" None)))
             (CIf (name_taken holder_t) (emitted "error" (EUnop OSome (name_in_use holder_t))) CSkip))
       (dispatch "delete"
          (shared_write (EBinop OLookup (idx_at "idx0") (field "id")) delete_id delete_name (by_id_row (dict_remove_body "floor" "_tup" "_acc" "_b")))
       (dispatch "update"
          (CIf name_free
             (shared_write (EBinop OLookup (idx_at "idx0") (field "id")) (update_into "idx0" "id" (idx_at "idx0"))
                (update_into "idx1" "name" (EBinop ODelete (idx_at "idx1") (EAccess (EVar "_r") "name")))
                (by_id_row (dict_update_body "floor" "a" renamed)))
             (emitted "error" (EUnop OSome (name_in_use holder_t))))
       (dispatch "floor_removed"
          (shared_write (EBinop OLookup (idx_at "idx2") (field "floor")) (clear_floor "idx0" "id") (clear_floor "idx1" "name")
             (EFold (ESort LikeBag on_floor) (idx_at "idx2") "_tup" "_acc" (dict_update_body "floor" "a" cleared)))
       (dispatch "by_id" (emitted "row" (EBinop OLookup (idx_at "idx0") (field "id")))
       (dispatch "by_name" (emitted "row" (EBinop OLookup (idx_at "idx1") (field "name")))
       (dispatch "by_floor" (emitted "ids" (flatmap_proj_set (EUnop OSetOfBag on_floor) "a" (EAccess (EVar "a") "id") (Some TString)))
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
    repeat apply tenv_wf_step; try apply tenv_wf_empty; apply type_wf_comp_sound; reflexivity.
Qed.

(* A run: a duplicate name is rejected on create and on update with the original's message, a duplicate id
   on create silently, as the original's generated ids never collide; clearing a floor moves its areas to no
   floor, which a read by the absent floor finds, a read by id or name finds the area or none, and a deleted
   area is gone from every read *)
Definition q (op id name : string) (floor : value) :=
  vrec [("floor", floor); ("id", vstr id); ("name", vstr name); ("op", vstr op)].

Definition area (id name : string) (floor : value) := vrec [("floor", floor); ("id", vstr id); ("name", vstr name)].

Definition run_queries :=
  [ q "create" "kitchen" "Kitchen" (vsome "g"); q "create" "bed" "Bedroom" (vsome "u");
    q "create" "hall" "Hall" (vsome "g"); q "create" "k2" "Kitchen" vnone; q "create" "hall" "Porch" vnone;
    q "by_floor" "" "" (vsome "g"); q "update" "hall" "Bedroom" (vsome "g"); q "update" "hall" "Lobby" (vsome "u");
    q "by_floor" "" "" (vsome "u"); q "floor_removed" "" "" (vsome "u"); q "by_floor" "" "" vnone;
    q "by_name" "" "Lobby" vnone; q "by_id" "bed" "" vnone; q "delete" "kitchen" "" vnone;
    q "by_id" "kitchen" "" vnone; q "by_name" "" "Kitchen" vnone; q "by_floor" "" "" (vsome "g") ].

Definition ans := vanswer [("error", vnone); ("ids", vset []); ("row", vnone)].

Definition expected :=
  [ ans "error" (vsome "The name Kitchen (Kitchen) is already in use"); ans "ids" (vset [vstr "kitchen"; vstr "hall"]);
    ans "error" (vsome "The name Bedroom (Bedroom) is already in use"); ans "ids" (vset [vstr "bed"; vstr "hall"]);
    ans "ids" (vset [vstr "bed"; vstr "hall"]); ans "row" (VOption (Some (area "hall" "Lobby" vnone)));
    ans "row" (VOption (Some (area "bed" "Bedroom" vnone))); ans "row" vnone; ans "row" vnone; ans "ids" (vset []) ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
