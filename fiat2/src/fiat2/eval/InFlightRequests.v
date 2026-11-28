(* Inspired by: apache/kafka clients/src/main/java/org/apache/kafka/clients/InFlightRequests.java:34 @ 995cfcf9
   Motivation: a Kafka client tracks the requests it has sent and not yet had answered, in a map from each node
     to the deque of its requests (:34), and keeps their total count by hand in a counter (:36), incremented when
     a request is added (:45-50), decremented when one completes (:65-69, :84-88) and reduced by the number
     cleared when a node's requests are all dropped (:144-153). Reads are the count of a node's requests (:107-110,
     the size of its deque), the total count (:123-125), and whether a node can take another request
     (canSendMore :96-100), which holds while it has fewer than the configured maximum of requests in flight,
     here 5. Here a request is a row keyed by its correlation id, and a completion removes the request with a
     given correlation id, where Kafka removes the oldest of the node's and the client then checks its
     correlation id against the response's. canSendMore's check that the last send has completed is left out.
   Patterns: unique-key check on insert; delete by a unique attribute; delete by an attribute; count by an
     attribute; count of all rows; several indexes on one table; table replaced by its indexes.
   Expected: the counts are lookups in count indexes on the node and on no attribute, each write maintains
     them incrementally, a completion finding its request's node through the index on correlation id, and
     dropping a node's requests taking its count off the total; the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.CountIndex
  fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl := [("id", TInt); ("node", TString)].

Definition row_ty := TRecord row_tl.

Definition query_ty := TRecord [("id", TInt); ("node", TString); ("op", TString)].

Definition Gstore : tenv := map.put (map.put map.empty "out" (TList TInt)) "sendable" (TList TBool).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition attr (x a : string) := EAccess (EVar x) a.

Definition row_of_query := ERecord [("id", field "id"); ("node", field "node")].

Definition to_node :=
  EUnop OLength (flatmap_filter_list (ELoc "requests") "r" (EBinop OEq (attr "r" "node") (field "node")) "r" None None).

Definition except (a : string) :=
  flatmap_filter_list (ELoc "requests") "r" (EUnop ONot (EBinop OEq (attr "r" a) (field a))) "r" None None.

Definition max_in_flight := EAtom (AInt 5).

(* table requests : list {id: int, node: string} where unique(id) in
   for q in queries:
     switch q.op:
       'add':           requests := q{id, node} :: requests
       'complete':      requests := [r | r <- requests, r.id != q.id]
       'clear_all':     requests := [r | r <- requests, r.node != q.node]
       'count_node':    out <- of_node
       'count':         out <- len(requests)
       'can_send_more': sendable <- of_node < 5
   where of_node = len([r | r <- requests, r.node == q.node]) *)
Definition source : scommand :=
  SLetConstrained "requests" row_ty [("_r", unique_cond "requests" ["id"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add") (SAssign "requests" (EBinop OCons row_of_query (ELoc "requests")) SSkip)
       (SIf (op_is "complete") (SAssign "requests" (except "id") SSkip)
       (SIf (op_is "clear_all") (SAssign "requests" (except "node") SSkip)
       (SIf (op_is "count_node") (SAssign "out" (EBinop OCons to_node (ELoc "out")) SSkip)
       (SIf (op_is "count") (SAssign "out" (EBinop OCons (EUnop OLength (ELoc "requests")) (ELoc "out")) SSkip)
       (SIf (op_is "can_send_more")
          (SAssign "sendable" (EBinop OCons (EBinop OLess to_node max_in_flight) (ELoc "sendable")) SSkip)
          SSkip))))))).

Definition rules : list rule :=
  [ Guard; CreateIdxs "requests" [UniqIdx ["id"]; DictIdx "node"; CountIdx ["node"]; CountIdx nil];
    FoldCons; UniqDelete; UniqDeleteWhere; DictDelete; DictRemove; CountDelete; CountKeyDelete; CountSub;
    AnnotateCollection; PushDownCollection; CountLookup; UniqLookup; DictLookup; UniqRead; DictRead; CountRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("requests", "tbl")] |}.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "requests") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 i2 i3 : expr) :=
  CAssign "requests" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2); ("idx3", i3)])]).

Definition emitted (x : string) (e : expr) := CAssign x (EBinop OCons e (ELoc x)).

Definition probe (k : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") k) (EAtom (AEmptyBag None)) "_r" (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")).

Definition key_guard := ELet row_of_query "_pk_row" (EBinop OEq (probe (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition count_at (tag : string) (k : expr) := EOptMatch (EBinop OLookup (idx_at tag) k) (EAtom (AInt 0)) "_n" (EVar "_n").

Definition of_node := count_at "idx2" (field "node").

(* let mut requests = {idx0 = unique_index(id), idx1 = bag_index(node), idx2 = count_index(node), idx3 = count_index()} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} then
           let r = q{id, node} in
           idx0, idx1, idx2, idx3 := idx0[r.id := r], idx1[r.node += {|r|}], idx2[r.node += 1], idx3[{} += 1]
       'complete':
         idx0, idx1, idx2, idx3 :=
           idx0 - q.id,
           match idx0[q.id] with none -> idx1 | some r -> idx1[r.node -= {|r|}],
           match idx0[q.id] with none -> idx2 | some r -> idx2[r.node -= 1],
           idx3[{} -= count(bag(idx0[q.id]))]
       'clear_all':
         idx0, idx1, idx2, idx3 :=
           fold(list(idx1[q.node] ?? {||}), idx0, (d, r) -> d - r.id), idx1 - q.node, idx2 - q.node, idx3[{} -= of_node]
       'count_node':    out <- of_node
       'count':         out <- idx3[{}] ?? 0
       'can_send_more': sendable <- of_node < 5
   where of_node = idx2[q.node] ?? 0 *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t)));
                               ("idx1", dict_fold Unranged "node" (EAtom (ANil row_t)));
                               ("idx2", count_fold ["node"] (EAtom (ANil row_t)));
                               ("idx3", count_fold nil (EAtom (ANil row_t)))])])
    "requests"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TInt row_tl); ("idx1", dict_ty Unranged TString row_tl);
                                     ("idx2", count_ty TString); ("idx3", count_ty (TRecord nil))])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf key_guard
             (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc")) (insert_into "idx1" (dict_body "node" "_tup" "_acc" "_b" None))
                (insert_into "idx2" (count_body ["node"])) (ELet (idx_at "idx3") "_acc" (count_body nil)))
             CSkip)
       (dispatch "complete"
          (write (EBinop ODelete (idx_at "idx0") (field "id"))
             (EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx1") "_tup"
                (ELet (idx_at "idx1") "_acc" (dict_remove_body "node" "_tup" "_acc" "_b")))
             (EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx2") "_r" (count_dec ["node"] (idx_at "idx2") (EVar "_r")))
             (ELet (idx_at "idx3") "_acc" (count_sub (EACFold AGCount (probe (field "id"))))))
       (dispatch "clear_all"
          (write
             (EFold (ESort LikeBag (EOptMatch (EBinop OLookup (idx_at "idx1") (field "node")) (EAtom (AEmptyBag None)) "_b" (EVar "_b")))
                (idx_at "idx0") "_tup" "_acc" (uniq_remove_body ["id"]))
             (EBinop ODelete (idx_at "idx1") (field "node")) (EBinop ODelete (idx_at "idx2") (field "node"))
             (ELet (idx_at "idx3") "_acc" (count_sub of_node)))
       (dispatch "count_node" (emitted "out" of_node)
       (dispatch "count" (emitted "out" (count_at "idx3" (ERecord nil)))
       (dispatch "can_send_more" (emitted "sendable" (EBinop OLess of_node max_in_flight))
          CSkip))))))).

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
   lowers its node's count and the total, and one of an unknown id changes nothing; dropping a node's requests
   lowers the total by their number *)
Definition q (op : string) (id : Z) (node : string) := vrec [("id", VInt id); ("node", vstr node); ("op", vstr op)].

Definition run_queries :=
  [ q "add" 1 "n1"; q "add" 2 "n1"; q "add" 3 "n2"; q "add" 1 "n2"; q "count_node" 0 "n1"; q "count" 0 "";
    q "can_send_more" 0 "n1"; q "add" 4 "n1"; q "add" 5 "n1"; q "add" 6 "n1"; q "can_send_more" 0 "n1";
    q "complete" 2 ""; q "count_node" 0 "n1"; q "count" 0 ""; q "complete" 99 ""; q "clear_all" 0 "n1";
    q "count_node" 0 "n1"; q "count" 0 ""; q "can_send_more" 0 "n1"; q "complete" 3 ""; q "count" 0 "";
    q "count_node" 0 "n2" ].

Definition counts := List.map (fun n : Z => VInt n) [2; 3; 4; 5; 0; 1; 0; 0]%Z.

Definition sendable := List.map VBool [true; false; true].

Example source_counts : outputs_at ["out"; "sendable"] "out" (elab nil source) run_queries = counts.
Proof. vm_compute. reflexivity. Qed.

Example target_counts : outputs_at ["out"; "sendable"] "out" target run_queries = counts.
Proof. vm_compute. reflexivity. Qed.

Example source_sendable : outputs_at ["out"; "sendable"] "sendable" (elab nil source) run_queries = sendable.
Proof. vm_compute. reflexivity. Qed.

Example target_sendable : outputs_at ["out"; "sendable"] "sendable" target run_queries = sendable.
Proof. vm_compute. reflexivity. Qed.
