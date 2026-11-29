(* Inspired by: kubernetes/client-go tools/cache/thread_safe_store.go:257 @ 96596e7a; the namespace index at
     tools/cache/index.go:85
   Motivation: an informer keeps a local copy of every object of one kind in a cluster, up to 150,000 pods
     (kubernetes/website docs/setup/best-practices/cluster-large.md), in a map by key plus named indexes from
     an indexed value to the set of keys, maintained by hand on every write (updateSingleIndex :175,
     deleteKeyFromIndex :242). Writes are add or update by key (:309, :313), which replaces the object with
     that key if any, and delete by key (:333). Reads are by key (:363) and by namespace (:466). The key is
     unique since it keys the map. Its hand-written maintenance has left a deleted object in an index when an
     index function failed (kubernetes/kubernetes#43566), and kept emptied sets forever
     (kubernetes/kubernetes#84959); here the indexes are proved to be those of the table.
   Patterns: upsert by a unique attribute; point lookup by a unique attribute; group lookup by an attribute;
     delete by a unique attribute; several indexes on one table; table replaced by its indexes.
   Expected: every lookup is an index probe, every write maintains both indexes incrementally, dropping a
     bucket when it empties, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("key", TString); ("namespace", TString); ("object", TString)].

Definition query_ty := TRecord [("key", TString); ("namespace", TString); ("object", TString); ("op", TString)].

Definition answer_ty := TRecord [("listed", TBag row_ty); ("row", TOption row_ty)].

Definition answer_fields := [("listed", EAtom (AEmptyBag (Some row_ty))); ("row", EAtom (ANone (Some row_ty)))].

Definition Gstore : tenv := map.put map.empty "out" (TList answer_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("key", field "key"); ("namespace", field "namespace"); ("object", field "object")].

Definition attr_is (attr : string) (k : expr) := EBinop OEq (EAccess (EVar "o") attr) k.

Definition by_attr (attr : string) (k : expr) := flatmap_filter_list (ELoc "items") "o" (attr_is attr k) "o" None None.

Definition the (l : expr) := EFold l (EAtom (ANone None)) "o" "found" (EUnop OSome (EVar "o")).

Definition remove (k : expr) := flatmap_filter_list (ELoc "items") "o" (EUnop ONot (attr_is "key" k)) "o" None None.

Definition emit (f : string) (e : expr) := SAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")) SSkip.

(* table items : list {key: string, namespace: string, object: string} where unique(key) in
   for q in queries:
     switch q.op:
       'update':       items := q{key, namespace, object} :: [o | o <- items, o.key != q.key]
       'delete':       items := [o | o <- items, o.key != q.key]
       'get':          out <- {row: fold([o | o <- items, o.key == q.key], none, (found, o) -> some(o))}
       'by_namespace': out <- {listed: bag([o | o <- items, o.namespace == q.namespace])} *)
Definition source : scommand :=
  SLetConstrained "items" row_ty [("_r", unique_cond "items" ["key"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "update") (SAssign "items" (EBinop OCons row_of_query (remove (field "key"))) SSkip)
       (SIf (op_is "delete") (SAssign "items" (remove (field "key")) SSkip)
       (SIf (op_is "get") (emit "row" (the (by_attr "key" (field "key"))))
       (SIf (op_is "by_namespace") (emit "listed" (EUnop OBagOfList (by_attr "namespace" (field "namespace"))))
          SSkip))))).

Definition rules : list rule :=
  [ CreateIdxs "items" [UniqIdx ["key"]; DictIdx "namespace"];
    FoldCons; UniqDelete; UniqCrossDelete; DictDelete; DictRemove; AnnotateCollection; PushDownCollection;
    UniqLookup; DictLookup; UniqRead; DictRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("items", "tbl")] |}.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "items") "idx") tag.

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition row_t := Some row_ty.

Definition row_tl := [("key", TString); ("namespace", TString); ("object", TString)].

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition write (i0 i1 : expr) := CAssign "items" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1)])]).

Definition removed_ns :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "key")) (idx_at "idx1") "_tup"
    (ELet (idx_at "idx1") "_acc" (dict_remove_body "namespace" "_tup" "_acc" "_b")).

(* let mut items = {idx0 = unique_index(key), idx1 = bag_index(namespace)} in
   for q in queries:
     switch q.op:
       'update':       let r = q{key, namespace, object} in idx0, idx1 := idx0[r.key := r], removed[r.namespace += {|r|}]
       'delete':       idx0, idx1 := idx0 - q.key, removed
       'get':          out <- {row: idx0[q.key]}
       'by_namespace': out <- {listed: idx1[q.namespace] ?? {||}}
   where removed = match idx0[q.key] with none -> idx1 | some o -> idx1[o.namespace -= {|o|}] *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["key"] (EAtom (ANil row_t)));
                               ("idx1", dict_fold Unranged "namespace" (EAtom (ANil row_t)))])])
    "items"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", dict_ty Unranged TString row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "update"
          (write (insert_into "idx0" (uniq_body ["key"] "_tup" "_acc"))
             (ELet removed_ns "_acc" (ELet row_of_query "_tup" (dict_body "namespace" "_tup" "_acc" "_b" None))))
       (dispatch "delete" (write (EBinop ODelete (idx_at "idx0") (field "key")) removed_ns)
       (dispatch "get" (emitted "row" (EBinop OLookup (idx_at "idx0") (field "key")))
       (dispatch "by_namespace"
          (emitted "listed" (EOptMatch (EBinop OLookup (idx_at "idx1") (field "namespace")) (EAtom (AEmptyBag None)) "_b"
                      (EVar "_b")))
          CSkip))))).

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

(* A run: an update replaces the object with its key, also across namespaces, a get of a deleted key finds
   none, and a delete of a missing key changes nothing *)
Definition q (op key ns obj : string) := vrec [("key", vstr key); ("namespace", vstr ns); ("object", vstr obj); ("op", vstr op)].

Definition item (key ns obj : string) := vrec [("key", vstr key); ("namespace", vstr ns); ("object", vstr obj)].

Definition run_queries :=
  [ q "update" "default/a" "default" "v1"; q "update" "kube/b" "kube" "v1"; q "update" "default/c" "default" "v1";
    q "by_namespace" "" "default" ""; q "update" "default/a" "default" "v2"; q "get" "default/a" "" "";
    q "update" "default/c" "kube" "v2"; q "by_namespace" "" "default" ""; q "by_namespace" "" "kube" "";
    q "delete" "default/a" "" ""; q "by_namespace" "" "default" ""; q "delete" "missing/x" "" "";
    q "get" "kube/b" "" ""; q "get" "default/a" "" "" ].

Definition ans := vanswer [("listed", vbag []); ("row", vnone)].

Definition expected :=
  [ ans "listed" (vbag [item "default/a" "default" "v1"; item "default/c" "default" "v1"]);
    ans "row" (VOption (Some (item "default/a" "default" "v2")));
    ans "listed" (vbag [item "default/a" "default" "v2"]);
    ans "listed" (vbag [item "kube/b" "kube" "v1"; item "default/c" "kube" "v2"]);
    ans "listed" (vbag []);
    ans "row" (VOption (Some (item "kube/b" "kube" "v1")));
    ans "row" vnone ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
