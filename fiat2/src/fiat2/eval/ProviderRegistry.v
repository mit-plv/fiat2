(* Inspired by: keycloak/keycloak model/infinispan/src/main/java/org/keycloak/models/cache/infinispan/entities/CachedRealm.java:301
     @ dd4ae31d1b67c91a7f85f7c60df5c9718b111f0a; reads at .../infinispan/RealmAdapter.java:1572, :1579
   Motivation: a realm caches its required-action providers in one list plus two maps, by id and by alias,
     filled by one loop and read by point lookups on either attribute. Writes go to the database and the
     cache is rebuilt (model/jpa/.../RealmAdapter.java): add (:1953), removal by id (:1975), and an admin
     update by id that may rename the alias (:2008, via AuthenticationManagementResource.java:1283). The id
     is a database primary key, but the alias is only checked on add, and no schema constraint backs it.
     A duplicate alias leaves both rows in the list while the cached map keeps the last one and the
     uncached lookup returns the first. Here both keys are declared, so every write is checked.
   Patterns: unique-key check on insert; unique-key check on update; point lookup by a unique attribute;
     update by a unique attribute; delete by a unique attribute; several indexes on one table; table
     replaced by its indexes.
   Expected: every key check and lookup is an index probe, every write maintains both indexes
     incrementally, and the list is erased. Currently the insert and lookups are, but the rename is checked
     by a full scan and rebuilds both indexes, and the removal rebuilds the alias index, so the list stays. *)

Require Import fiat2.Language fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.DictIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("alias", TString); ("id", TString); ("name", TString)].

Definition provider (id alias name : string) :=
  ERecord [("alias", EAtom (AString alias)); ("id", EAtom (AString id)); ("name", EAtom (AString name))].

Definition loaded (t : option type) :=
  EBinop OCons (provider "p1" "UPDATE_PASSWORD" "Update Password")
    (EBinop OCons (provider "p2" "VERIFY_EMAIL" "Verify Email") (EAtom (ANil t))).

Definition by_attr (attr k : string) :=
  EUnop OBagOfList (flatmap_filter_list (ELoc "providers") "p"
                    (EBinop OEq (EAccess (EVar "p") attr) (EAtom (AString k))) "p" None None).

Definition id_is (k : string) := EBinop OEq (EAccess (EVar "p") "id") (EAtom (AString k)).

Definition rename (l : expr) (t : option type) (id alias : string) :=
  EFlatmap LikeList l "p"
    (EBinop OCons
       (EIf (id_is id)
          (ERecord [("alias", EAtom (AString alias)); ("id", EAccess (EVar "p") "id"); ("name", EAccess (EVar "p") "name")])
          (EVar "p"))
       (EAtom (ANil t))).

Definition remove (l : expr) (t : option type) (id : string) :=
  flatmap_filter_list l "p" (EUnop ONot (id_is id)) "p" t t.

Definition source : scommand :=
  SLetConstrained "providers" row_ty
    [("_r", erase_annot (unique_cond "providers" ["id"] row_ty));
     ("_r", erase_annot (unique_cond "providers" ["alias"] row_ty))]
    (SSeq (SForeach (loaded None) "a" (SAssign "providers" (EBinop OCons (EVar "a") (ELoc "providers")) SSkip))
       (SSeq (SLet (by_attr "id" "p2") "by_id" SSkip)
          (SSeq (SLet (by_attr "alias" "VERIFY_EMAIL") "by_alias" SSkip)
             (SSeq (SAssign "providers" (rename (ELoc "providers") None "p2" "CONFIRM_EMAIL") SSkip)
                (SAssign "providers" (remove (ELoc "providers") None "p1") SSkip))))).

Definition rules : list rule :=
  [ Guard; AndTrue; IfConst; CreateIdxs "providers" [DictIdx "id"; DictIdx "alias"];
    DictSnoc; FoldCons; DictDelete; AnnotateCollection; PushDownCollection; DictLookup; DictRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("providers", "tbl")] |}.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "providers") "idx") tag.

Definition probe (tag : string) (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AEmptyBag None)) "_b" (EVar "_b").

Definition key_guard (tag attr : string) :=
  ELet (EVar "a") "_pk_row" (EBinop OEq (probe tag (EAccess (EVar "_pk_row") attr)) (EAtom (AEmptyBag None))).

Definition insert_into (tag attr : string) :=
  ELet (idx_at tag) "_acc" (ELet (EVar "a") "_tup" (dict_body attr "_tup" "_acc" "_b" None)).

Definition row_tl := [("alias", TString); ("id", TString); ("name", TString)].

Definition tbl := EAccess (ELoc "providers") "tbl".

Definition key_cond (attr : string) :=
  EBinop OEq
    (EUnop OLength
       (flatmap_filter_list tbl "_r2" (EBinop OEq (EAccess (EVar "_r2") attr) (EAccess (EVar "_r") attr)) "_r2" None None))
    (EAtom (AInt 1%Z)).

Definition full_key_check (l : expr) (attr : string) :=
  ELet l "_new"
    (EFold (EVar "_new") (EAtom (ABool true)) "_r" "_acc"
       (EIf (EBinop OEq
               (EACFold AGCount
                  (flatmap_filter_bag (EUnop OBagOfList (EVar "_new")) "_r2"
                     (EBinop OEq (EAccess (EVar "_r2") attr) (EAccess (EVar "_r") attr)) "_r2" (Some row_ty) (Some row_ty)))
               (EAtom (AInt 1%Z)))
          (EVar "_acc") (EAtom (ABool false)))).

Definition renamed := rename tbl (Some row_ty) "p2" "CONFIRM_EMAIL".

Definition removed := remove tbl (Some row_ty) "p1".

Example compiled :
  compile_anno (map.empty : tenv) map.empty annotated =
    Success
      (CLetMut
         (ERecord [("tbl", EAtom (ANil (Some row_ty)));
                   ("idx", ERecord [("idx0", dict_fold "id" (EAtom (ANil (Some row_ty))));
                                    ("idx1", dict_fold "alias" (EAtom (ANil (Some row_ty))))])])
         "providers"
         (Some (TRecord [("idx", TRecord [("idx0", dict_ty TString row_tl); ("idx1", dict_ty TString row_tl)]);
                         ("tbl", TList row_ty)]))
         [IndexInv "providers" ["tbl"] ["idx"; "idx0"] "_h" (dict_fold "id" (EVar "_h"));
          IndexInv "providers" ["tbl"] ["idx"; "idx1"] "_h" (dict_fold "alias" (EVar "_h"));
          ConstraintInv "providers" ["tbl"] "_r" (key_cond "id");
          ConstraintInv "providers" ["tbl"] "_r" (key_cond "alias")]
         (CSeq
            (CForeach (loaded (Some row_ty)) "a"
               (CIf (EBinop OAnd (key_guard "idx0" "id") (key_guard "idx1" "alias"))
                  (CAssign "providers"
                     (ERecord [("tbl", EBinop OCons (EVar "a") tbl);
                               ("idx", ERecord [("idx0", insert_into "idx0" "id");
                                                ("idx1", insert_into "idx1" "alias")])]))
                  CSkip))
            (CSeq (CLet (probe "idx0" (EAtom (AString "p2"))) "by_id" CSkip)
               (CSeq (CLet (probe "idx1" (EAtom (AString "VERIFY_EMAIL"))) "by_alias" CSkip)
                  (CSeq
                     (CIf (EBinop OAnd (full_key_check renamed "id") (full_key_check renamed "alias"))
                        (CAssign "providers"
                           (ERecord [("tbl", renamed);
                                     ("idx", ERecord [("idx0", dict_fold "id" renamed);
                                                      ("idx1", dict_fold "alias" renamed)])]))
                        CSkip)
                     (CAssign "providers"
                        (ERecord [("tbl", removed);
                                  ("idx", ERecord [("idx0", EBinop ODelete (idx_at "idx0") (EAtom (AString "p1")));
                                                   ("idx1", dict_fold "alias" removed)])]))))))).
Proof. reflexivity. Qed.
