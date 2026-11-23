(* Inspired by: keycloak/keycloak model/infinispan/src/main/java/org/keycloak/models/cache/infinispan/entities/CachedRealm.java:301
     @ dd4ae31d1b67c91a7f85f7c60df5c9718b111f0a; reads at .../infinispan/RealmAdapter.java:1572, :1579
   Motivation: a realm caches its required-action providers in one list plus two maps, by id and by alias,
     filled by one loop and read by point lookups on either attribute. The id is a database primary key,
     but the alias is only checked when a provider is added (model/jpa/.../RealmAdapter.java:1953), not when
     an admin update renames it (:2008, via AuthenticationManagementResource.java:1283), and no schema
     constraint backs it. A duplicate alias leaves both rows in the list while the cached map keeps the
     last one and the uncached lookup returns the first. Here both keys are declared, so every insert is
     checked.
   Patterns: unique-key check on insert; point lookup by a unique attribute; several indexes on one table;
     table replaced by its indexes.
   Expected: both key checks on insert become index probes, each lookup a probe into its own index, and the
     list is erased, leaving only the two maintained indexes. *)

Require Import fiat2.Language fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.DictIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline.
Require Import coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List.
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
  ESort LikeList (flatmap_filter_list (ELoc "providers") "p"
                    (EBinop OEq (EAccess (EVar "p") attr) (EAtom (AString k))) "p" None None).

Definition source : scommand :=
  SLetConstrained "providers" row_ty
    [("_r", erase_annot (unique_cond "providers" ["id"] row_ty));
     ("_r", erase_annot (unique_cond "providers" ["alias"] row_ty))]
    (SSeq (SForeach (loaded None) "a" (SAssign "providers" (EBinop OCons (EVar "a") (ELoc "providers")) SSkip))
       (SSeq (SLet (by_attr "id" "p2") "by_id" SSkip) (SLet (by_attr "alias" "VERIFY_EMAIL") "by_alias" SSkip))).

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

Example compiled :
  compile_anno (tenv := tenv) annotated =
    Success
      (CLetMut
         (ERecord [("idx", ERecord [("idx0", dict_fold "id" (EAtom (ANil (Some row_ty))));
                                    ("idx1", dict_fold "alias" (EAtom (ANil (Some row_ty))))])])
         "providers"
         (Some (TRecord [("idx", TRecord [("idx0", dict_ty TString row_tl); ("idx1", dict_ty TString row_tl)])]))
         nil
         (CSeq
            (CForeach (loaded (Some row_ty)) "a"
               (CIf (EBinop OAnd (key_guard "idx0" "id") (key_guard "idx1" "alias"))
                  (CAssign "providers"
                     (ERecord [("idx", ERecord [("idx0", insert_into "idx0" "id");
                                                ("idx1", insert_into "idx1" "alias")])]))
                  CSkip))
            (CSeq
               (CLet (ESort LikeBag (probe "idx0" (EAtom (AString "p2")))) "by_id" CSkip)
               (CLet (ESort LikeBag (probe "idx1" (EAtom (AString "VERIFY_EMAIL")))) "by_alias" CSkip)))).
Proof. reflexivity. Qed.
