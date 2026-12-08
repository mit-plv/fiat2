(* Inspired by: kubernetes/client-go tools/cache/thread_safe_store.go:257 @ 96596e7a; the namespace index at
     tools/cache/index.go:85; the object-count quota at kubernetes/kubernetes
     staging/src/k8s.io/apiserver/pkg/quota/v1/generic/evaluator.go:185 @ c92a66da
   Motivation: an informer keeps a local, indexed copy of the objects of one kind in a Kubernetes cluster, up
     to 150,000 pods (kubernetes/website docs/setup/best-practices/cluster-large.md), so that controllers read
     them by key or by namespace without asking the API server; reads by namespace come back in no particular
     order. The resource-quota controller counts the objects of a namespace by listing them this way. The key
     is unique since it keys the map.
   Patterns: upsert by a unique attribute; point lookup by a unique attribute; group lookup by an attribute;
     count by an attribute; delete by a unique attribute; several indexes on one table; table replaced by its indexes.
   Expected: every lookup is an index probe, the count one in a count index on the namespace, every write
     maintains the three indexes incrementally, dropping a bucket or a count when it empties, and the list is
     erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.KeyCheck
  fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.CountIndex fiat2.FlatmapForms fiat2.index.ShareLookup fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("key", TString); ("namespace", TString); ("object", TString)].

Definition query_ty := TRecord [("key", TString); ("namespace", TString); ("object", TString); ("op", TString)].

Definition answer_ty := TRecord [("count", TInt); ("listed", TBag row_ty); ("row", TOption row_ty)].

Definition answer_fields :=
  [("count", EAtom (AInt 0)); ("listed", EAtom (AEmptyBag (Some row_ty))); ("row", EAtom (ANone (Some row_ty)))].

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
       'by_namespace': out <- {listed: bag(of_namespace)}
       'count':        out <- {count: len(of_namespace)}
   where of_namespace = [o | o <- items, o.namespace == q.namespace] *)
Definition source : scommand :=
  SLetConstrained "items" row_ty [("_r", unique_cond "items" ["key"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "update") (SAssign "items" (EBinop OCons row_of_query (remove (field "key"))) SSkip)
       (SIf (op_is "delete") (SAssign "items" (remove (field "key")) SSkip)
       (SIf (op_is "get") (emit "row" (the (by_attr "key" (field "key"))))
       (SIf (op_is "by_namespace") (emit "listed" (EUnop OBagOfList (by_attr "namespace" (field "namespace"))))
       (SIf (op_is "count") (emit "count" (EUnop OLength (by_attr "namespace" (field "namespace"))))
          SSkip)))))).

Definition annotated :=
  {| program := source;
     indexes := [("items", [UniqIdx ["key"]; DictIdx "namespace"; CountIdx ["namespace"]])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "items") "idx") tag.

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition row_t := Some row_ty.

Definition row_tl := [("key", TString); ("namespace", TString); ("object", TString)].

Definition count_at (tag : string) (k : expr) := EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AInt 0)) "_n" (EVar "_n").

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition write (i0 i1 i2 : expr) := CAssign "items" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2)])]).

Definition removed_ns :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "key")) (idx_at "idx1") "_tup"
    (ELet (idx_at "idx1") "_acc" (dict_remove_body "namespace" "_tup" "_acc" "_b")).

Definition removed_count :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "key")) (idx_at "idx2") "_r" (count_dec ["namespace"] (idx_at "idx2") (EVar "_r")).


(* A write whose lookup s the cleanup makes once, as _found *)
Definition shared_write (s : expr) (i0 i1 i2 : expr) := CAssign "items" (shared_idxs s "_found" [("idx0", i0); ("idx1", i1); ("idx2", i2)]).

(* let mut items = {idx0 = unique_index(key), idx1 = bag_index(namespace), idx2 = count_index(namespace)} in
   for q in queries:
     switch q.op:
       'update':
         let r = q{key, namespace, object} in
         let found = idx0[q.key] in
         idx0, idx1, idx2 := idx0[r.key := r], removed[r.namespace += {|r|}], uncounted[r.namespace += 1]
       'delete':       let found = idx0[q.key] in idx0, idx1, idx2 := idx0 - q.key, removed, uncounted
       'get':          out <- {row: idx0[q.key]}
       'by_namespace': out <- {listed: idx1[q.namespace] ?? {||}}
       'count':        out <- {count: idx2[q.namespace] ?? 0}
   where removed = match found with none -> idx1 | some o -> idx1[o.namespace -= {|o|}],
         uncounted = match found with none -> idx2 | some o -> idx2[o.namespace -= 1] *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["key"] (EAtom (ANil row_t)));
                               ("idx1", dict_fold Unranged "namespace" (EAtom (ANil row_t)));
                               ("idx2", count_fold ["namespace"] (EAtom (ANil row_t)))])])
    "items"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", dict_ty Unranged TString row_tl);
                                     ("idx2", count_ty TString)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "update"
          (shared_write (EBinop OLookup (idx_at "idx0") (field "key")) (insert_into "idx0" (uniq_body ["key"] "_tup" "_acc"))
             (ELet removed_ns "_acc" (ELet row_of_query "_tup" (dict_body "namespace" "_tup" "_acc" "_b" None)))
             (ELet removed_count "_acc" (ELet row_of_query "_tup" (count_body ["namespace"]))))
       (dispatch "delete" (shared_write (EBinop OLookup (idx_at "idx0") (field "key")) (EBinop ODelete (idx_at "idx0") (field "key")) removed_ns removed_count)
       (dispatch "get" (emitted "row" (EBinop OLookup (idx_at "idx0") (field "key")))
       (dispatch "by_namespace"
          (emitted "listed" (EOptMatch (EBinop OLookup (idx_at "idx1") (field "namespace")) (EAtom (AEmptyBag None)) "_b"
                      (EVar "_b")))
       (dispatch "count" (emitted "count" (count_at "idx2" (field "namespace")))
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
    repeat apply tenv_wf_step; try apply tenv_wf_empty; apply type_wf_comp_sound; reflexivity.
Qed.

(* A run: an update replaces the object with its key, also across namespaces, and counts it once, a get of a
   deleted key finds none, and a delete of a missing key changes nothing *)
Definition q (op key ns obj : string) := vrec [("key", vstr key); ("namespace", vstr ns); ("object", vstr obj); ("op", vstr op)].

Definition item (key ns obj : string) := vrec [("key", vstr key); ("namespace", vstr ns); ("object", vstr obj)].

Definition run_queries :=
  [ q "update" "default/a" "default" "v1"; q "update" "kube/b" "kube" "v1"; q "update" "default/c" "default" "v1";
    q "by_namespace" "" "default" ""; q "count" "" "default" ""; q "update" "default/a" "default" "v2";
    q "count" "" "default" ""; q "get" "default/a" "" ""; q "update" "default/c" "kube" "v2";
    q "by_namespace" "" "default" ""; q "by_namespace" "" "kube" ""; q "count" "" "default" ""; q "count" "" "kube" "";
    q "delete" "default/a" "" ""; q "by_namespace" "" "default" ""; q "count" "" "default" "";
    q "delete" "missing/x" "" ""; q "count" "" "missing" ""; q "get" "kube/b" "" ""; q "get" "default/a" "" "" ].

Definition ans := vanswer [("count", VInt 0); ("listed", vbag []); ("row", vnone)].

Definition count (n : Z) := ans "count" (VInt n).

Definition expected :=
  [ ans "listed" (vbag [item "default/a" "default" "v1"; item "default/c" "default" "v1"]);
    count 2; count 2;
    ans "row" (VOption (Some (item "default/a" "default" "v2")));
    ans "listed" (vbag [item "default/a" "default" "v2"]);
    ans "listed" (vbag [item "kube/b" "kube" "v1"; item "default/c" "kube" "v2"]);
    count 1; count 2;
    ans "listed" (vbag []);
    count 0; count 0;
    ans "row" (VOption (Some (item "kube/b" "kube" "v1")));
    ans "row" vnone ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
