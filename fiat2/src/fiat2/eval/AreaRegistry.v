(* Inspired by: home-assistant/core homeassistant/helpers/area_registry.py:169 @ e751cd2b; the write hooks at
     helpers/registry.py:38, :61 and the name index at helpers/normalized_name_base_registry.py:48
   Motivation: the registry of the rooms in a home keeps its areas in a dict by id, plus an index from each
     floor to the areas on it, and another from each normalized name to its area, all maintained by hand on
     every write. Writes are create (:276), delete by id (:325), update by id of the name or the floor (:381),
     and, when a floor is removed, clearing the floor of every area on it (:520), an update by id per area
     read by floor, written here as the one update by floor that the loop computes. Reads are by id (:241),
     by name (:250) and by floor (:211). The id is unique by construction (generate_id_from_name) and the
     normalized name is checked on create and on update. Here both are declared keys, the name standing for
     the normalized name.
   Patterns: unique-key check on insert; unique-key check on update; point lookup by a unique attribute;
     group lookup by an attribute; update by a unique attribute; update by an attribute; delete by a unique
     attribute; several indexes on one table; table replaced by its indexes.
   Expected: every key check and lookup is an index probe, every write maintains all three indexes
     incrementally, and the list is erased. Currently the update by floor finds its rows by a scan of
     the list and rebuilds the id and name indexes from it, so the list stays. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("floor", TOption TString); ("id", TString); ("name", TString)].

Definition query_ty := TRecord [("floor", TOption TString); ("id", TString); ("name", TString); ("op", TString)].

Definition Gstore : tenv := map.put map.empty "out" (TList (TBag row_ty)).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("floor", field "floor"); ("id", field "id"); ("name", field "name")].

Definition attr_is (attr : string) (k : expr) := EBinop OEq (EAccess (EVar "a") attr) k.

Definition by_attr (attr : string) (k : expr) :=
  EUnop OBagOfList (flatmap_filter_list (ELoc "areas") "a" (attr_is attr k) "a" None None).

Definition remove (l : expr) (t : option type) (id : expr) :=
  flatmap_filter_list l "a" (EUnop ONot (attr_is "id" id)) "a" t t.

Definition updated (floor name : expr) := ERecord [("floor", floor); ("id", EAccess (EVar "a") "id"); ("name", name)].

Definition update_where (l : expr) (t : option type) (attr : string) (k floor name : expr) :=
  EFlatmap LikeList l "a"
    (EBinop OCons
       (EIf (attr_is attr k) (updated floor name) (EVar "a"))
       (EAtom (ANil t))).

Definition emit (e : expr) := SAssign "out" (EBinop OCons e (ELoc "out")) SSkip.

Definition source : scommand :=
  SLetConstrained "areas" row_ty
    [("_r", erase_annot (unique_cond "areas" ["id"] row_ty));
     ("_r", erase_annot (unique_cond "areas" ["name"] row_ty))]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "create") (SAssign "areas" (EBinop OCons row_of_query (ELoc "areas")) SSkip)
       (SIf (op_is "delete") (SAssign "areas" (remove (ELoc "areas") None (field "id")) SSkip)
       (SIf (op_is "update")
          (SAssign "areas" (update_where (ELoc "areas") None "id" (field "id") (field "floor") (field "name")) SSkip)
       (SIf (op_is "floor_removed")
          (SAssign "areas"
             (update_where (ELoc "areas") None "floor" (field "floor") (EAtom (ANone (Some TString)))
                (EAccess (EVar "a") "name")) SSkip)
       (SIf (op_is "by_id") (emit (by_attr "id" (field "id")))
       (SIf (op_is "by_name") (emit (by_attr "name" (field "name")))
       (SIf (op_is "by_floor") (emit (by_attr "floor" (field "floor")))
          SSkip)))))))).

Definition rules : list rule :=
  [ Guard; AndTrue; IfConst; CreateIdxs "areas" [UniqIdx "id"; UniqIdx "name"; DictIdx "floor"];
    UniqUpdate; FoldCons; UniqDelete; UniqCrossDelete; DictDelete; DictRemove; DictUpdate; AnnotateCollection; PushDownCollection;
    UniqLookup; DictLookup; UniqRead; DictRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("areas", "tbl")] |}.

Definition tbl := EAccess (ELoc "areas") "tbl".

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "areas") "idx") tag.

Definition probe (tag : string) (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AEmptyBag None)) "_r"
    (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition key_guard (tag attr : string) :=
  ELet row_of_query "_pk_row" (EBinop OEq (probe tag (EAccess (EVar "_pk_row") attr)) (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition row_t := Some row_ty.

Definition row_tl := [("floor", TOption TString); ("id", TString); ("name", TString)].

Definition renamed := updated (field "floor") (field "name").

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
    (ELet deleted "_acc" (ELet (ELet (EVar "_r") "a" renamed) "_tup" (uniq_body attr "_tup" "_acc"))).

Definition by_id :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (EAtom (ANil None)) "_r" (EBinop OCons (EVar "_r") (EAtom (ANil None))).

Definition renamed_tbl := update_where tbl row_t "id" (field "id") (field "floor") (field "name").

Definition cleared_tbl :=
  update_where tbl row_t "floor" (field "floor") (EAtom (ANone (Some TString))) (EAccess (EVar "a") "name").

Definition unique_on (attr : string) :=
  EBinop OEq
    (EUnop OLength
       (flatmap_filter_list tbl "_r2" (EBinop OEq (EAccess (EVar "_r2") attr) (EAccess (EVar "_r") attr)) "_r2"
          None None))
    (EAtom (AInt 1)).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition emitted (e : expr) := CAssign "out" (EBinop OCons e (ELoc "out")).

Definition write (t i0 i1 i2 : expr) :=
  CAssign "areas" (ERecord [("tbl", t); ("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2)])]).

Definition target : command :=
  CLetMut
    (ERecord [("tbl", EAtom (ANil row_t));
              ("idx", ERecord [("idx0", uniq_fold "id" (EAtom (ANil row_t)));
                               ("idx1", uniq_fold "name" (EAtom (ANil row_t)));
                               ("idx2", dict_fold "floor" (EAtom (ANil row_t)))])])
    "areas"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", uniq_ty TString row_tl);
                                     ("idx2", dict_ty (TOption TString) row_tl)]);
                    ("tbl", TList row_ty)]))
    [IndexInv "areas" ["tbl"] ["idx"; "idx0"] "_h" (uniq_fold "id" (EVar "_h"));
     IndexInv "areas" ["tbl"] ["idx"; "idx1"] "_h" (uniq_fold "name" (EVar "_h"));
     IndexInv "areas" ["tbl"] ["idx"; "idx2"] "_h" (dict_fold "floor" (EVar "_h"));
     ConstraintInv "areas" ["tbl"] "_r" (unique_on "id");
     ConstraintInv "areas" ["tbl"] "_r" (unique_on "name")]
    (CForeach (EVar "queries") "q"
       (dispatch "create"
          (CIf (EBinop OAnd (key_guard "idx0" "id") (key_guard "idx1" "name"))
             (write (EBinop OCons row_of_query tbl)
                (insert_into "idx0" (uniq_body "id" "_tup" "_acc"))
                (insert_into "idx1" (uniq_body "name" "_tup" "_acc"))
                (insert_into "idx2" (dict_body "floor" "_tup" "_acc" "_b" None)))
             CSkip)
       (dispatch "delete"
          (write (remove tbl row_t (field "id")) delete_id delete_name
             (EFold by_id (idx_at "idx2") "_tup" "_acc" (dict_remove_body "floor" "_tup" "_acc" "_b")))
       (dispatch "update"
          (CIf name_free
             (write renamed_tbl (update_into "idx0" "id" delete_id) (update_into "idx1" "name" delete_name)
                (EFold by_id (idx_at "idx2") "_tup" "_acc" (dict_update_body "floor" "a" renamed)))
             CSkip)
       (dispatch "floor_removed"
          (write cleared_tbl (uniq_fold "id" cleared_tbl) (uniq_fold "name" cleared_tbl)
             (EFold (flatmap_filter_list tbl "a" (attr_is "floor" (field "floor")) "a" row_t row_t) (idx_at "idx2")
                "_tup" "_acc" (dict_update_body "floor" "a" (updated (EAtom (ANone (Some TString))) (EAccess (EVar "a") "name")))))
       (dispatch "by_id" (emitted (probe "idx0" (field "id")))
       (dispatch "by_name" (emitted (probe "idx1" (field "name")))
       (dispatch "by_floor"
          (emitted (EOptMatch (EBinop OLookup (idx_at "idx2") (field "floor")) (EAtom (AEmptyBag None)) "_b"
                      (EVar "_b")))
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
