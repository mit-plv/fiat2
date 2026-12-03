(* Inspired by: apache/kafka clients/src/main/java/org/apache/kafka/clients/InFlightRequests.java:34 @ 995cfcf9
   Motivation: a Kafka client tracks the requests it has sent and not yet had answered, in a map from each node
     to the deque of its requests, newest first, and keeps their total count by hand in a counter. Responses
     from a node come in the order of its requests, so a completion takes the node's oldest request, while a
     request expecting no response is completed as the node's newest, the last sent; dropping a node's requests
     returns them oldest first. Reads are the count of a node's requests, the total, the last sent, and whether
     a node can take another request, which holds while it has fewer than the configured maximum, here 5. A
     completion, or a read of the last sent, at a node with none is an error. The client numbers its requests
     by a counter and checks nothing; here the correlation id is a declared key.
   Patterns: unique-key check on insert; delete by a unique attribute; delete by an attribute; first and last
     lookup by an attribute; count by an attribute; count of all rows; several indexes on one table; table
     replaced by its indexes.
   Expected: the node's requests, in order, are the bucket of a list index on the node, from which the oldest,
     the newest and the cleared requests are read; the counts, and the check for a node with none, are lookups
     in count indexes on the node and on no attribute; each write maintains the indexes incrementally, a
     completion taking its request out of its bucket through the index on correlation id, and dropping a
     node's requests taking its count off the total; the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.ListIndex fiat2.index.CountIndex
  fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl := [("id", TInt); ("node", TString)].

Definition row_ty := TRecord row_tl.

Definition query_ty := TRecord [("id", TInt); ("node", TString); ("op", TString)].

Definition answer_ty :=
  TRecord [("cleared", TList row_ty); ("completed", TOption row_ty); ("count", TInt); ("error", TOption TString);
           ("last", TOption row_ty); ("sendable", TBool)].

Definition answer_fields :=
  [("cleared", EAtom (ANil (Some row_ty))); ("completed", EAtom (ANone (Some row_ty))); ("count", EAtom (AInt 0));
   ("error", EAtom (ANone (Some TString))); ("last", EAtom (ANone (Some row_ty))); ("sendable", EAtom (ABool false))].

Definition Gstore : tenv := map.put map.empty "out" (TList answer_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition attr (x a : string) := EAccess (EVar x) a.

Definition row_of_query := ERecord [("id", field "id"); ("node", field "node")].

Definition node_rows := flatmap_filter_list (ELoc "requests") "r" (EBinop OEq (attr "r" "node") (field "node")) "r" None None.

Definition to_node := EUnop OLength node_rows.

Definition except (a : string) (k : expr) :=
  flatmap_filter_list (ELoc "requests") "r" (EUnop ONot (EBinop OEq (attr "r" a) k)) "r" None None.

Definition max_in_flight := EAtom (AInt 5).

Definition emit (f : string) (e : expr) := SAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")) SSkip.

(* The first of a list, and its last *)
Definition first (l : expr) (t : option type) := EFold l (EAtom (ANone t)) "r" "found" (EUnop OSome (EVar "r")).

Definition last (l : expr) (t : option type) :=
  EFold l (EAtom (ANone t)) "r" "found" (EUnop OSome (EOptMatch (EVar "found") (EVar "r") "f" (EVar "f"))).

Definition reversed (l : expr) :=
  EFold l (EAtom (ANil None)) "r" "acc" (EBinop OConcat (EVar "acc") (EBinop OCons (EVar "r") (EAtom (ANil None)))).

Definition list_of_opt (o : expr) (t : option type) :=
  EOptMatch o (EAtom (ANil t)) "o" (EBinop OCons (EVar "o") (EAtom (ANil None))).

Definition none_in_flight (count : expr) := EBinop OEq count (EAtom (AInt 0)).

Definition no_requests :=
  EUnop OSome (EBinop OConcatString (EAtom (AString "There are no in-flight requests for node ")) (field "node")).

Definition complete (o : expr) :=
  SIf (none_in_flight to_node) (emit "error" no_requests)
    (SForeach (list_of_opt o (Some row_ty)) "o"
       (SSeq (emit "completed" (EUnop OSome (EVar "o"))) (SAssign "requests" (except "id" (attr "o" "id")) SSkip))).

(* table requests : list {id: int, node: string} where unique(id) in
   for q in queries:
     switch q.op:
       'add':                requests := q{id, node} :: requests
       'complete_next':      complete(fold(of_node, none, (found, r) -> some(found ?? r)))
       'complete_last_sent': complete(fold(of_node, none, (found, r) -> some(r)))
       'last_sent':
         if len(of_node) == 0 then out <- {error: no_requests}
         else out <- {last: fold(of_node, none, (found, r) -> some(r))}
       'clear_all':
         out <- {cleared: fold(of_node, [], (acc, r) -> acc ++ [r])};
         requests := [r | r <- requests, r.node != q.node]
       'count_node':         out <- {count: len(of_node)}
       'count':              out <- {count: len(requests)}
       'can_send_more':      out <- {sendable: len(of_node) < 5}
   where of_node = [r | r <- requests, r.node == q.node],
         no_requests = some('There are no in-flight requests for node ' ++ q.node),
         complete(e) = if len(of_node) == 0 then out <- {error: no_requests}
                       else for o in list(e):
                              out <- {completed: some(o)};
                              requests := [r | r <- requests, r.id != o.id] *)
Definition source : scommand :=
  SLetConstrained "requests" row_ty [("_r", unique_cond "requests" ["id"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add") (SAssign "requests" (EBinop OCons row_of_query (ELoc "requests")) SSkip)
       (SIf (op_is "complete_next") (complete (last node_rows (Some row_ty)))
       (SIf (op_is "complete_last_sent") (complete (first node_rows (Some row_ty)))
       (SIf (op_is "last_sent") (SIf (none_in_flight to_node) (emit "error" no_requests) (emit "last" (first node_rows None)))
       (SIf (op_is "clear_all")
          (SSeq (emit "cleared" (reversed node_rows)) (SAssign "requests" (except "node" (field "node")) SSkip))
       (SIf (op_is "count_node") (emit "count" to_node)
       (SIf (op_is "count") (emit "count" (EUnop OLength (ELoc "requests")))
       (SIf (op_is "can_send_more") (emit "sendable" (EBinop OLess to_node max_in_flight))
          SSkip))))))))).

Definition rules : list rule :=
  [ CreateIdxs "requests" [UniqIdx ["id"]; ListIdx "node"; CountIdx ["node"]; CountIdx nil];
    FoldCons; UniqDelete; UniqDeleteWhere; ListDelete; ListRemove; CountDelete; CountKeyDelete; CountSub;
    AnnotateCollection; PushDownCollection; CountLookup; UniqLookup; ListLookup; UniqRead; ListRead; CountRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("requests", "tbl")] |}.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "requests") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 i2 i3 : expr) :=
  CAssign "requests" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2); ("idx3", i3)])]).

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition probe (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") k) (EAtom (AEmptyBag None)) "_r" (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition key_guard := ELet row_of_query "_pk_row" (EBinop OEq (probe (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition count_at (tag : string) (k : expr) := EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AInt 0)) "_n" (EVar "_n").

Definition of_node := count_at "idx2" (field "node").

Definition bucket := EOptMatch (EBinop OLookup (idx_at "idx1") (field "node")) (EAtom (ANil None)) "_b" (EVar "_b").

Definition by_id (tag x : string) (body : expr) := EOptMatch (EBinop OLookup (idx_at "idx0") (attr "o" "id")) (idx_at tag) x body.

Definition complete_t (o : expr) :=
  CIf (none_in_flight of_node) (emitted "error" no_requests)
    (CForeach (EOptMatch o (EAtom (ANil row_t)) "o" (EBinop OCons (EVar "o") (EAtom (ANil row_t)))) "o"
       (CSeq (emitted "completed" (EUnop OSome (EVar "o")))
          (write (EBinop ODelete (idx_at "idx0") (attr "o" "id"))
             (by_id "idx1" "_tup" (ELet (idx_at "idx1") "_acc" (list_remove_body "node" "_tup" "_acc" "_b")))
             (by_id "idx2" "_r" (count_dec ["node"] (idx_at "idx2") (EVar "_r")))
             (ELet (idx_at "idx3") "_acc" (count_sub (EACFold AGCount (probe (attr "o" "id")))))))).

(* let mut requests = {idx0 = unique_index(id), idx1 = list_index(node), idx2 = count_index(node), idx3 = count_index()} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} then
           let r = q{id, node} in
           idx0, idx1, idx2, idx3 := idx0[r.id := r], idx1[r.node ::= r], idx2[r.node += 1], idx3[{} += 1]
       'complete_next':      complete(fold(bucket, none, (found, r) -> some(found ?? r)))
       'complete_last_sent': complete(fold(bucket, none, (found, r) -> some(r)))
       'last_sent':
         if of_node == 0 then out <- {error: no_requests}
         else out <- {last: fold(bucket, none, (found, r) -> some(r))}
       'clear_all':
         out <- {cleared: fold(bucket, [], (acc, r) -> acc ++ [r])};
         idx0, idx1, idx2, idx3 := fold(bucket, idx0, (d, r) -> d - r.id), idx1 - q.node, idx2 - q.node, idx3[{} -= of_node]
       'count_node':         out <- {count: of_node}
       'count':              out <- {count: idx3[{}] ?? 0}
       'can_send_more':      out <- {sendable: of_node < 5}
   where bucket = idx1[q.node] ?? [], of_node = idx2[q.node] ?? 0, no_requests is as in the source,
         complete(e) = if of_node == 0 then out <- {error: no_requests}
                       else for o in list(e):
                              out <- {completed: some(o)};
                              idx0, idx1, idx2, idx3 :=
                                idx0 - o.id,
                                match idx0[o.id] with none -> idx1 | some r -> idx1[r.node -= [r]],
                                match idx0[o.id] with none -> idx2 | some r -> idx2[r.node -= 1],
                                idx3[{} -= count(bag(idx0[o.id]))] *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t)));
                               ("idx1", list_fold "node" (EAtom (ANil row_t)));
                               ("idx2", count_fold ["node"] (EAtom (ANil row_t)));
                               ("idx3", count_fold nil (EAtom (ANil row_t)))])])
    "requests"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TInt row_tl); ("idx1", list_ty TString row_tl);
                                     ("idx2", count_ty TString); ("idx3", count_ty (TRecord nil))])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf key_guard
             (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc")) (insert_into "idx1" (list_body "node" "_tup" "_acc" "_b" None))
                (insert_into "idx2" (count_body ["node"])) (ELet (idx_at "idx3") "_acc" (count_body nil)))
             CSkip)
       (dispatch "complete_next" (complete_t (last bucket row_t))
       (dispatch "complete_last_sent" (complete_t (first bucket row_t))
       (dispatch "last_sent" (CIf (none_in_flight of_node) (emitted "error" no_requests) (emitted "last" (first bucket row_t)))
       (dispatch "clear_all"
          (CSeq
             (emitted "cleared"
                (EFold bucket (EAtom (ANil row_t)) "r" "acc" (EBinop OConcat (EVar "acc") (EBinop OCons (EVar "r") (EAtom (ANil row_t))))))
             (write (EFold bucket (idx_at "idx0") "_tup" "_acc" (uniq_remove_body ["id"]))
                (EBinop ODelete (idx_at "idx1") (field "node")) (EBinop ODelete (idx_at "idx2") (field "node"))
                (ELet (idx_at "idx3") "_acc" (count_sub of_node))))
       (dispatch "count_node" (emitted "count" of_node)
       (dispatch "count" (emitted "count" (count_at "idx3" (ERecord nil)))
       (dispatch "can_send_more" (emitted "sendable" (EBinop OLess of_node max_in_flight))
          CSkip))))))))).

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

(* A run: a duplicate correlation id is rejected; a node takes requests until it has five in flight; a completion
   takes its node's oldest request, or, of the last sent, its newest, lowering its node's count and the total; the
   last sent is the node's newest; a completion or a read of the last sent at a node with none is an error;
   dropping a node's requests returns them oldest first and lowers the total by their number *)
Definition q (op : string) (id : Z) (node : string) := vrec [("id", VInt id); ("node", vstr node); ("op", vstr op)].

Definition req (id : Z) (node : string) := vrec [("id", VInt id); ("node", vstr node)].

Definition run_queries :=
  [ q "add" 1 "n1"; q "add" 2 "n1"; q "add" 3 "n2"; q "add" 1 "n2"; q "count_node" 0 "n1"; q "count" 0 "";
    q "can_send_more" 0 "n1"; q "last_sent" 0 "n1"; q "add" 4 "n1"; q "add" 5 "n1"; q "add" 6 "n1";
    q "can_send_more" 0 "n1"; q "complete_next" 0 "n1"; q "count_node" 0 "n1"; q "count" 0 ""; q "last_sent" 0 "n1";
    q "complete_last_sent" 0 "n1"; q "complete_next" 0 "n1"; q "complete_next" 0 "n9"; q "clear_all" 0 "n1"; q "count_node" 0 "n1"; q "count" 0 "";
    q "can_send_more" 0 "n1"; q "last_sent" 0 "n1"; q "complete_next" 0 "n2"; q "count" 0 ""; q "count_node" 0 "n2";
    q "complete_last_sent" 0 "n2" ].

Definition ans := vanswer [("cleared", VList []); ("completed", vnone); ("count", VInt 0); ("error", vnone);
                           ("last", vnone); ("sendable", VBool false)].

Definition no_requests_at (node : string) := ans "error" (vsome ("There are no in-flight requests for node " ++ node)).

Definition count (n : Z) := ans "count" (VInt n).

Definition expected :=
  [ count 2; count 3; ans "sendable" (VBool true); ans "last" (VOption (Some (req 2 "n1")));
    ans "sendable" (VBool false); ans "completed" (VOption (Some (req 1 "n1"))); count 4; count 5;
    ans "last" (VOption (Some (req 6 "n1"))); ans "completed" (VOption (Some (req 6 "n1")));
    ans "completed" (VOption (Some (req 2 "n1"))); no_requests_at "n9"; ans "cleared" (VList [req 4 "n1"; req 5 "n1"]);
    count 0; count 1; ans "sendable" (VBool true); no_requests_at "n1"; ans "completed" (VOption (Some (req 3 "n2")));
    count 0; count 0; no_requests_at "n2" ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
