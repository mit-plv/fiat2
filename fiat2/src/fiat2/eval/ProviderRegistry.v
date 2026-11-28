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
     incrementally, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.UniqueIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("alias", TString); ("id", TString); ("name", TString)].

Definition query_ty := TRecord [("alias", TString); ("id", TString); ("name", TString); ("op", TString)].

Definition Gstore : tenv := map.put map.empty "out" (TList (TOption row_ty)).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("alias", field "alias"); ("id", field "id"); ("name", field "name")].

Definition id_is (k : expr) := EBinop OEq (EAccess (EVar "p") "id") k.

Definition by_attr (attr : string) (k : expr) :=
  flatmap_filter_list (ELoc "providers") "p" (EBinop OEq (EAccess (EVar "p") attr) k) "p" None None.

Definition the (l : expr) := EFold l (EAtom (ANone None)) "p" "found" (EUnop OSome (EVar "p")).

Definition rename (l : expr) (t : option type) (id alias : expr) :=
  EFlatmap LikeList l "p"
    (EBinop OCons
       (EIf (id_is id)
          (ERecord [("alias", alias); ("id", EAccess (EVar "p") "id"); ("name", EAccess (EVar "p") "name")])
          (EVar "p"))
       (EAtom (ANil t))).

Definition remove (l : expr) (t : option type) (id : expr) :=
  flatmap_filter_list l "p" (EUnop ONot (id_is id)) "p" t t.

Definition emit (e : expr) := SAssign "out" (EBinop OCons e (ELoc "out")) SSkip.

(* table providers : list {alias: string, id: string, name: string} where unique(id), unique(alias) in
   for q in queries:
     switch q.op:
       'add':      providers := q{alias, id, name} :: providers
       'rename':   providers := [if p.id == q.id then {alias: q.alias, id: p.id, name: p.name} else p | p <- providers]
       'remove':   providers := [p | p <- providers, p.id != q.id]
       'by_id':    out <- fold([p | p <- providers, p.id == q.id], none, (found, p) -> some(p))
       'by_alias': out <- fold([p | p <- providers, p.alias == q.alias], none, (found, p) -> some(p)) *)
Definition source : scommand :=
  SLetConstrained "providers" row_ty
    [("_r", unique_cond "providers" ["id"] row_ty);
     ("_r", unique_cond "providers" ["alias"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add") (SAssign "providers" (EBinop OCons row_of_query (ELoc "providers")) SSkip)
       (SIf (op_is "rename") (SAssign "providers" (rename (ELoc "providers") None (field "id") (field "alias")) SSkip)
       (SIf (op_is "remove") (SAssign "providers" (remove (ELoc "providers") None (field "id")) SSkip)
       (SIf (op_is "by_id") (emit (the (by_attr "id" (field "id"))))
       (SIf (op_is "by_alias") (emit (the (by_attr "alias" (field "alias"))))
          SSkip)))))).

Definition rules : list rule :=
  [ Guard; CreateIdxs "providers" [UniqIdx ["id"]; UniqIdx ["alias"]];
    UniqUpdate; FoldCons; UniqDelete; UniqCrossDelete; AnnotateCollection; PushDownCollection; UniqLookup; UniqRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("providers", "tbl")] |}.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "providers") "idx") tag.

Definition probe (tag : string) (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AEmptyBag None)) "_r"
    (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition key_guard (tag attr : string) :=
  ELet row_of_query "_pk_row" (EBinop OEq (probe tag (EAccess (EVar "_pk_row") attr)) (EAtom (AEmptyBag None))).

Definition insert_into (tag attr : string) :=
  ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" (uniq_body [attr] "_tup" "_acc")).

Definition row_tl := [("alias", TString); ("id", TString); ("name", TString)].

Definition renamed_row :=
  ERecord [("alias", field "alias"); ("id", EAccess (EVar "p") "id"); ("name", EAccess (EVar "p") "name")].

Definition alias_free :=
  EBinop OEq
    (EFlatmap LikeBag (probe "idx0" (field "id")) "p"
       (flatmap_filter_bag (probe "idx1" (EAccess renamed_row "alias")) "_pk_scan"
          (EUnop ONot (EBinop OEq (EAccess (EVar "_pk_scan") "id") (field "id"))) "_pk_scan" None None))
    (EAtom (AEmptyBag None)).

Definition delete_id := EBinop ODelete (idx_at "idx0") (field "id").

Definition delete_alias :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx1") "_r"
    (EBinop ODelete (idx_at "idx1") (EAccess (EVar "_r") "alias")).

Definition update_into (tag attr : string) (deleted : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at tag) "_r"
    (ELet deleted "_acc" (ELet (ELet (EVar "_r") "p" renamed_row) "_tup" (uniq_body [attr] "_tup" "_acc"))).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition emitted (e : expr) := CAssign "out" (EBinop OCons e (ELoc "out")).

(* let mut providers = {idx0 = unique_index(id), idx1 = unique_index(alias)} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} && bag(idx1[q.alias]) == {||} then
           let r = q{alias, id, name} in idx0, idx1 := idx0[r.id := r], idx1[r.alias := r]
       'rename':
         if {| s | p <- bag(idx0[q.id]), s <- bag(idx1[q.alias]), s.id != q.id |} == {||} then
           idx0, idx1 :=
             match idx0[q.id] with none -> idx0 | some p -> idx0[p.id := renamed(p)],
             match idx0[q.id] with none -> idx1 | some p -> (idx1 - p.alias)[q.alias := renamed(p)]
       'remove':   idx0, idx1 := idx0 - q.id, match idx0[q.id] with none -> idx1 | some p -> idx1 - p.alias
       'by_id':    out <- idx0[q.id]
       'by_alias': out <- idx1[q.alias]
   where renamed(p) = {alias: q.alias, id: p.id, name: p.name} *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil (Some row_ty))));
                               ("idx1", uniq_fold ["alias"] (EAtom (ANil (Some row_ty))))])])
    "providers"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", uniq_ty TString row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf (EBinop OAnd (key_guard "idx0" "id") (key_guard "idx1" "alias"))
             (CAssign "providers"
                (ERecord [("idx", ERecord [("idx0", insert_into "idx0" "id");
                                           ("idx1", insert_into "idx1" "alias")])]))
             CSkip)
       (dispatch "rename"
          (CIf alias_free
             (CAssign "providers"
                (ERecord [("idx", ERecord [("idx0", update_into "idx0" "id" (idx_at "idx0"));
                                           ("idx1", update_into "idx1" "alias"
                                                      (EBinop ODelete (idx_at "idx1") (EAccess (EVar "_r") "alias")))])]))
             CSkip)
       (dispatch "remove"
          (CAssign "providers" (ERecord [("idx", ERecord [("idx0", delete_id); ("idx1", delete_alias)])]))
       (dispatch "by_id" (emitted (EBinop OLookup (idx_at "idx0") (field "id")))
       (dispatch "by_alias" (emitted (EBinop OLookup (idx_at "idx1") (field "alias")))
          CSkip)))))).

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

(* A run: duplicate ids and aliases are rejected on add and on rename, a rename to the alias a row already has
   is kept, a rename of a missing id changes nothing, and a removed alias can be taken again *)
Definition q (op id alias name : string) :=
  vrec [("alias", vstr alias); ("id", vstr id); ("name", vstr name); ("op", vstr op)].

Definition prov (id alias name : string) := vrec [("alias", vstr alias); ("id", vstr id); ("name", vstr name)].

Definition run_queries :=
  [ q "add" "a1" "x" "N1"; q "add" "a2" "y" "N2"; q "add" "a3" "x" "N3"; q "add" "a1" "z" "N4";
    q "by_alias" "" "x" ""; q "rename" "a2" "x" ""; q "rename" "a2" "w" ""; q "by_alias" "" "y" "";
    q "by_alias" "" "w" ""; q "remove" "a1" "" ""; q "by_id" "a1" "" ""; q "add" "a3" "x" "N3";
    q "rename" "a3" "x" ""; q "by_alias" "" "x" ""; q "rename" "a9" "v" ""; q "by_id" "a2" "" "" ].

Definition expected :=
  [ VOption (Some (prov "a1" "x" "N1")); vnone; VOption (Some (prov "a2" "w" "N2")); vnone;
    VOption (Some (prov "a3" "x" "N3")); VOption (Some (prov "a2" "w" "N2")) ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
