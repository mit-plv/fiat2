(* Inspired by: apache/kafka clients/src/main/java/org/apache/kafka/clients/InFlightRequests.java:34 @ 995cfcf9;
     the timeout check at :171, made on each poll at
     clients/src/main/java/org/apache/kafka/clients/NetworkClient.java:725
   Motivation: a Kafka client tracks the requests it has sent and not yet had answered, in a map from each node
     to the deque of its requests, newest first, and keeps their total count by hand in a counter. Responses
     from a node come in the order of its requests, so a completion takes the node's oldest request, while a
     request expecting no response is completed as the node's newest, the last sent; dropping a node's requests
     returns them oldest first. Reads are the count of a node's requests, the total, the last sent, whether a
     node can take another request, which holds while it has fewer than the configured maximum, here 5, and
     the nodes with a request past its timeout, by a scan of all requests. A completion, or a read of the last
     sent, at a node with none is an error. The client numbers its requests by a counter and checks nothing;
     here the correlation id is a declared key.
   Patterns: unique-key check on insert; delete by a unique attribute; delete by an attribute; first and last
     lookup by an attribute; count by an attribute; count of all rows; range lookup by an attribute; several
     indexes on one table; table replaced by its indexes.
   Expected: the node's requests, in order, are the bucket of a list index on the node, from which the oldest,
     the newest and the cleared requests are read; the counts, and the check for a node with none, are lookups
     in count indexes on the node and on no attribute; the nodes past their deadline are read from the buckets
     of a ranged index on the deadline before the current time; each write maintains the indexes
     incrementally, a completion taking its request out of its buckets through the index on correlation id,
     and dropping a node's requests taking its count off the total; the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.ListIndex fiat2.index.CountIndex
  fiat2.FlatmapForms fiat2.index.ShareLookup fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl := [("deadline", TInt); ("id", TInt); ("node", TString)].

Definition row_ty := TRecord row_tl.

Definition query_ty := TRecord [("id", TInt); ("node", TString); ("now", TInt); ("op", TString); ("timeout", TInt)].

Definition answer_ty :=
  TRecord [("cleared", TList row_ty); ("completed", TOption row_ty); ("count", TInt); ("error", TOption TString);
           ("last", TOption row_ty); ("nodes", TSet TString); ("sendable", TBool)].

Definition answer_fields :=
  [("cleared", EAtom (ANil (Some row_ty))); ("completed", EAtom (ANone (Some row_ty))); ("count", EAtom (AInt 0));
   ("error", EAtom (ANone (Some TString))); ("last", EAtom (ANone (Some row_ty)));
   ("nodes", EAtom (AEmptySet (Some TString))); ("sendable", EAtom (ABool false))].

Definition Gstore : tenv := map.put map.empty "out" (TList answer_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition attr (x a : string) := EAccess (EVar x) a.

Definition row_of_query :=
  ERecord [("deadline", EBinop OPlus (field "now") (field "timeout")); ("id", field "id"); ("node", field "node")].

Definition timed_out :=
  EUnop OSetOfList
    (EFlatmap LikeList (ELoc "requests") "r"
       (EIf (EBinop OLess (attr "r" "deadline") (field "now")) (EBinop OCons (attr "r" "node") (EAtom (ANil None))) (EAtom (ANil None)))).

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

(* table requests : list {deadline: int, id: int, node: string} where unique(id) in
   for q in queries:
     switch q.op:
       'add':                requests := sent :: requests
       'complete_next':      complete(fold(of_node, none, (found, r) -> some(found ?? r)))
       'complete_last_sent': complete(fold(of_node, none, (found, r) -> some(r)))
       'last_sent':
         if len(of_node) == 0 then out <~ {error: no_requests}
         else out <~ {last: fold(of_node, none, (found, r) -> some(r))}
       'clear_all':
         out <~ {cleared: fold(of_node, [], (acc, r) -> acc ++ [r])};
         requests := [r | r <- requests, r.node != q.node]
       'count_node':         out <~ {count: len(of_node)}
       'count':              out <~ {count: len(requests)}
       'can_send_more':      out <~ {sendable: len(of_node) < 5}
       'timed_out':          out <~ {nodes: set([r.node | r <- requests, r.deadline < q.now])}
   where sent = {deadline: q.now + q.timeout, id: q.id, node: q.node},
         of_node = [r | r <- requests, r.node == q.node],
         no_requests = some('There are no in-flight requests for node ' ++ q.node),
         complete(e) = if len(of_node) == 0 then out <~ {error: no_requests}
                       else for o in list(e):
                              out <~ {completed: some(o)};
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
       (SIf (op_is "timed_out") (emit "nodes" timed_out)
          SSkip)))))))))).

Definition annotated :=
  {| program := source;
     indexes := [("requests", [UniqIdx ["id"]; ListIdx "node"; CountIdx ["node"];
                               CountIdx nil; RangeIdx "deadline"])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "requests") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 i2 i3 i4 : expr) :=
  CAssign "requests" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2); ("idx3", i3); ("idx4", i4)])]).

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition probe (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") k) (EAtom (AEmptyBag None)) "_r" (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition key_guard := ELet row_of_query "_pk_row" (EBinop OEq (probe (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition count_at (tag : string) (k : expr) := EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AInt 0)) "_n" (EVar "_n").

Definition of_node := count_at "idx2" (field "node").

Definition bucket := EOptMatch (EBinop OLookup (idx_at "idx1") (field "node")) (EAtom (ANil None)) "_b" (EVar "_b").

Definition expired :=
  EFlatmap LikeBag (EUnop ODictValues (ETernop ODictRange (idx_at "idx4") (EAtom (ANone (Some TInt))) (EUnop OSome (field "now"))))
    "_b" (EVar "_b").

Definition by_id (tag x : string) (body : expr) := EOptMatch (EBinop OLookup (idx_at "idx0") (attr "o" "id")) (idx_at tag) x body.

(* A write whose lookup s the cleanup makes once, as x *)
Definition shared_write (s : expr) (x : string) (i0 i1 i2 i3 i4 : expr) := CAssign "requests" (shared_idxs s x [("idx0", i0); ("idx1", i1); ("idx2", i2); ("idx3", i3); ("idx4", i4)]).

(* A count taken off once, the count's lookup l made once as _found *)
Definition count_sub_once (l c : expr) : expr :=
  EOptMatch (EBinop OLookup (EVar "_acc") (ERecord nil)) (EVar "_acc") "_n"
    (ELet l "_found"
       (share l "_found"
          (EIf (EBinop OEq (EVar "_n") c) (EBinop ODelete (EVar "_acc") (ERecord nil))
             (ETernop OInsert (EVar "_acc") (ERecord nil) (EBinop OMinus (EVar "_n") c))))).

Definition complete_t (o : expr) :=
  CIf (none_in_flight of_node) (emitted "error" no_requests)
    (CForeach (EOptMatch o (EAtom (ANil row_t)) "o" (EBinop OCons (EVar "o") (EAtom (ANil row_t)))) "o"
       (CSeq (emitted "completed" (EUnop OSome (EVar "o")))
          (shared_write (EBinop OLookup (idx_at "idx0") (attr "o" "id")) "_found'" (EBinop ODelete (idx_at "idx0") (attr "o" "id"))
             (by_id "idx1" "_tup" (ELet (idx_at "idx1") "_acc" (list_remove_body "node" "_tup" "_acc" "_b")))
             (by_id "idx2" "_r" (count_dec ["node"] (idx_at "idx2") (EVar "_r")))
             (ELet (idx_at "idx3") "_acc"
                (count_sub_once (EBinop OLookup (idx_at "idx0") (attr "o" "id")) (EACFold AGCount (probe (attr "o" "id")))))
             (by_id "idx4" "_tup" (ELet (idx_at "idx4") "_acc" (dict_remove_body "deadline" "_tup" "_acc" "_b")))))).


(* let mut requests =
     {idx0 = unique_index(id), idx1 = list_index(node), idx2 = count_index(node), idx3 = count_index(),
      idx4 = range_index(deadline)} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} then
           idx0, idx1, idx2, idx3, idx4 :=
             idx0[sent.id := sent], idx1[sent.node ::= sent], idx2[sent.node += 1], idx3[{} += 1],
             idx4[sent.deadline += {|sent|}]
       'complete_next':      complete(fold(bucket, none, (found, r) -> some(found ?? r)))
       'complete_last_sent': complete(fold(bucket, none, (found, r) -> some(r)))
       'last_sent':
         if of_node == 0 then out <~ {error: no_requests}
         else out <~ {last: fold(bucket, none, (found, r) -> some(r))}
       'clear_all':
         out <~ {cleared: fold(bucket, [], (acc, r) -> acc ++ [r])};
         let found = idx1[q.node] in
         idx0, idx1, idx2, idx3, idx4 :=
           fold(found ?? [], idx0, (d, r) -> d - r.id), idx1 - q.node, idx2 - q.node, idx3[{} -= of_node],
           fold(found ?? [], idx4, (d, r) -> d[r.deadline -= {|r|}])
       'count_node':         out <~ {count: of_node}
       'count':              out <~ {count: idx3[{}] ?? 0}
       'can_send_more':      out <~ {sendable: of_node < 5}
       'timed_out':          out <~ {nodes: { r.node | r <- set({| r | b <- values(idx4[.. q.now)), r <- b |}) }}
   where sent is as in the source, bucket = idx1[q.node] ?? [], of_node = idx2[q.node] ?? 0, no_requests is as in the source,
         complete(e) = if of_node == 0 then out <~ {error: no_requests}
                       else for o in list(e):
                              out <~ {completed: some(o)};
                              let found = idx0[o.id] in
                              idx0, idx1, idx2, idx3, idx4 :=
                                idx0 - o.id,
                                match found with none -> idx1 | some r -> idx1[r.node -= [r]],
                                match found with none -> idx2 | some r -> idx2[r.node -= 1],
                                idx3[{} -= count(bag(found))],
                                match found with none -> idx4 | some r -> idx4[r.deadline -= {|r|}] *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t)));
                               ("idx1", list_fold "node" (EAtom (ANil row_t)));
                               ("idx2", count_fold ["node"] (EAtom (ANil row_t)));
                               ("idx3", count_fold nil (EAtom (ANil row_t)));
                               ("idx4", dict_fold Ranged "deadline" (EAtom (ANil row_t)))])])
    "requests"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TInt row_tl); ("idx1", list_ty TString row_tl);
                                     ("idx2", count_ty TString); ("idx3", count_ty (TRecord nil));
                                     ("idx4", dict_ty Ranged TInt row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf key_guard
             (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc")) (insert_into "idx1" (list_body "node" "_tup" "_acc" "_b" None))
                (insert_into "idx2" (count_body ["node"])) (ELet (idx_at "idx3") "_acc" (count_body nil))
                (insert_into "idx4" (dict_body "deadline" "_tup" "_acc" "_b" None)))
             CSkip)
       (dispatch "complete_next" (complete_t (last bucket row_t))
       (dispatch "complete_last_sent" (complete_t (first bucket row_t))
       (dispatch "last_sent" (CIf (none_in_flight of_node) (emitted "error" no_requests) (emitted "last" (first bucket row_t)))
       (dispatch "clear_all"
          (CSeq
             (emitted "cleared"
                (EFold bucket (EAtom (ANil row_t)) "r" "acc" (EBinop OConcat (EVar "acc") (EBinop OCons (EVar "r") (EAtom (ANil row_t))))))
             (shared_write (EBinop OLookup (idx_at "idx1") (field "node")) "_found'" (EFold bucket (idx_at "idx0") "_tup" "_acc" (uniq_remove_body ["id"]))
                (EBinop ODelete (idx_at "idx1") (field "node")) (EBinop ODelete (idx_at "idx2") (field "node"))
                (ELet (idx_at "idx3") "_acc" (count_sub_once (EBinop OLookup (idx_at "idx2") (field "node")) of_node))
                (EFold bucket (idx_at "idx4") "_tup" "_acc" (dict_remove_body "deadline" "_tup" "_acc" "_b"))))
       (dispatch "count_node" (emitted "count" of_node)
       (dispatch "count" (emitted "count" (count_at "idx3" (ERecord nil)))
       (dispatch "can_send_more" (emitted "sendable" (EBinop OLess of_node max_in_flight))
       (dispatch "timed_out" (emitted "nodes" (flatmap_proj_set (EUnop OSetOfBag expired) "r" (attr "r" "node") (Some TString)))
          CSkip)))))))))).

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
   dropping a node's requests returns them oldest first and lowers the total by their number; the timeout read
   gives the nodes of the requests in flight past their deadline, one at the current time not yet past *)
Definition q (op : string) (id : Z) (node : string) (now timeout : Z) :=
  vrec [("id", VInt id); ("node", vstr node); ("now", VInt now); ("op", vstr op); ("timeout", VInt timeout)].

Definition add (id : Z) (node : string) (now timeout : Z) := q "add" id node now timeout.

Definition at_node (op node : string) := q op 0 node 0 0.

Definition timed_out_at (now : Z) := q "timed_out" 0 "" now 0.

Definition req (deadline id : Z) (node : string) := vrec [("deadline", VInt deadline); ("id", VInt id); ("node", vstr node)].

Definition run_queries :=
  [ add 1 "n1" 1 10; add 2 "n1" 2 10; add 3 "n2" 3 2; add 1 "n2" 4 10; at_node "count_node" "n1"; at_node "count" "";
    at_node "can_send_more" "n1"; at_node "last_sent" "n1"; timed_out_at 6; timed_out_at 12; add 4 "n1" 4 10;
    add 5 "n1" 5 10; add 6 "n1" 6 10; at_node "can_send_more" "n1"; at_node "complete_next" "n1";
    at_node "count_node" "n1"; at_node "count" ""; at_node "last_sent" "n1"; at_node "complete_last_sent" "n1";
    at_node "complete_next" "n1"; at_node "complete_next" "n9"; at_node "clear_all" "n1"; at_node "count_node" "n1";
    at_node "count" ""; at_node "can_send_more" "n1"; at_node "last_sent" "n1"; timed_out_at 100;
    at_node "complete_next" "n2"; at_node "count" ""; at_node "count_node" "n2"; at_node "complete_last_sent" "n2";
    timed_out_at 100 ].

Definition ans := vanswer [("cleared", VList []); ("completed", vnone); ("count", VInt 0); ("error", vnone);
                           ("last", vnone); ("nodes", vset []); ("sendable", VBool false)].

Definition no_requests_at (node : string) := ans "error" (vsome ("There are no in-flight requests for node " ++ node)).

Definition count (n : Z) := ans "count" (VInt n).

Definition nodes (ns : list string) := ans "nodes" (vset (List.map vstr ns)).

Definition expected :=
  [ count 2; count 3; ans "sendable" (VBool true); ans "last" (VOption (Some (req 12 2 "n1"))); nodes ["n2"];
    nodes ["n1"; "n2"]; ans "sendable" (VBool false); ans "completed" (VOption (Some (req 11 1 "n1"))); count 4;
    count 5; ans "last" (VOption (Some (req 16 6 "n1"))); ans "completed" (VOption (Some (req 16 6 "n1")));
    ans "completed" (VOption (Some (req 12 2 "n1"))); no_requests_at "n9";
    ans "cleared" (VList [req 14 4 "n1"; req 15 5 "n1"]); count 0; count 1; ans "sendable" (VBool true);
    no_requests_at "n1"; nodes ["n2"]; ans "completed" (VOption (Some (req 5 3 "n2"))); count 0; count 0;
    no_requests_at "n2"; nodes [] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
