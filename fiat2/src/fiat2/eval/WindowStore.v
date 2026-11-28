(* Inspired by: apache/kafka streams/src/main/java/org/apache/kafka/streams/state/internals/InMemoryWindowStore.java:78
     @ 995cfcf9
   Motivation: a window store keeps the records of a stream by the start time of their window, in a sorted map
     from start time to the records of that window (:78), because every read of it is a range of start times
     (fetchAll :398, by subMap :434), which gives the records in order of start time, then of key, and
     retention drops a range too: the windows that start before the oldest live time (removeExpiredSegments
     :637, by headMap(minLiveTime, false).clear() :642). With duplicates retained (:76), as for stream-stream
     joins, a put adds a record (:224-226), under its key tagged with a sequence number (wrapForDups :651).
     Kafka's time ranges are closed; here the upper bound is exclusive, and records with the same start and
     key are in order of value, where Kafka's are in order of put.
   Patterns: range lookup by an attribute; delete by a range of an attribute; table replaced by its indexes.
   Expected: the range lookup reads the buckets of a ranged index in the range and sorts their records,
     retention restricts the index to the live start times, a put inserts into the index, and the list is
     erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface
  fiat2.index.DictIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("key", TString); ("start", TInt); ("value", TString)].

Definition query_ty :=
  TRecord [("from", TInt); ("key", TString); ("min_live", TInt); ("op", TString); ("start", TInt); ("until", TInt);
           ("value", TString)].

Definition Gstore : tenv := map.put map.empty "out" (TList (TList row_ty)).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("key", field "key"); ("start", field "start"); ("value", field "value")].

Definition start_before (t : expr) := EBinop OLess (EAccess (EVar "w") "start") t.

Definition in_window := EBinop OAnd (EUnop ONot (start_before (field "from"))) (start_before (field "until")).

Definition live := flatmap_filter_list (ELoc "windows") "w" (EUnop ONot (start_before (field "min_live"))) "w" None None.

Definition sorted_by (k : string) (b : expr) :=
  EFlatmap LikeList
    (ESort LikeBag
       (EFlatmap LikeBag b "w"
          (EBinop OBagInsert (EAtom (AEmptyBag None)) (ERecord [("k", EAccess (EVar "w") k); ("v", EVar "w")]))))
    "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil None))).

Definition emit (e : expr) := SAssign "out" (EBinop OCons e (ELoc "out")) SSkip.

(* table windows : list {key: string, start: int, value: string} in
   for q in queries:
     switch q.op:
       'put':       windows := q{key, start, value} :: windows
       'fetch_all': out <- [p.v | p <- list({| {k: w.start, v: w} | w <- bag([w | w <- windows, !(w.start < q.from) && w.start < q.until]) |})]
       'expire':    windows := [w | w <- windows, !(w.start < q.min_live)] *)
Definition source : scommand :=
  SLetConstrained "windows" row_ty nil
    (SForeach (EVar "queries") "q"
       (SIf (op_is "put") (SAssign "windows" (EBinop OCons row_of_query (ELoc "windows")) SSkip)
       (SIf (op_is "fetch_all")
          (emit (sorted_by "start" (EUnop OBagOfList (flatmap_filter_list (ELoc "windows") "w" in_window "w" None None))))
       (SIf (op_is "expire") (SAssign "windows" live SSkip)
          SSkip)))).

Definition rules : list rule :=
  [ CreateIdxs "windows" [RangeIdx "start"]; FoldCons; RangeWrite; AnnotateCollection; PushDownCollection;
    RangeLookup; DictRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("windows", "tbl")] |}.

Definition idx := EAccess (EAccess (ELoc "windows") "idx") "idx0".

Definition row_t := Some row_ty.

Definition write (i : expr) := CAssign "windows" (ERecord [("idx", ERecord [("idx0", i)])]).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

(* let mut windows = {idx0 = range_index(start)} in
   for q in queries:
     switch q.op:
       'put':       let r = q{key, start, value} in idx0 := idx0[r.start += {|r|}]
       'fetch_all': out <- [p.v | p <- list({| {k: w.start, v: w} | w <- {| r | b <- values(idx0[q.from .. q.until)), r <- b |} |})]
       'expire':    idx0 := idx0[q.min_live ..) *)
Definition target : command :=
  CLetMut (ERecord [("idx", ERecord [("idx0", dict_fold Ranged "start" (EAtom (ANil row_t)))])]) "windows"
    (Some (TRecord [("idx", TRecord [("idx0", dict_ty Ranged TInt [("key", TString); ("start", TInt); ("value", TString)])])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "put" (write (ELet idx "_acc" (ELet row_of_query "_tup" (dict_body "start" "_tup" "_acc" "_b" None))))
       (dispatch "fetch_all"
          (CAssign "out"
             (EBinop OCons
                (EFlatmap LikeList
                   (ESort LikeBag
                      (flatmap_proj_bag
                         (EFlatmap LikeBag
                            (EUnop ODictValues (ETernop ODictRange idx (EUnop OSome (field "from")) (EUnop OSome (field "until"))))
                            "_b" (EVar "_b"))
                         "w" (ERecord [("k", EAccess (EVar "w") "start"); ("v", EVar "w")]) (Some (TRecord [("k", TInt); ("v", row_ty)]))))
                   "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil row_t))))
                (ELoc "out")))
       (dispatch "expire" (write (ETernop ODictRange idx (EUnop OSome (field "min_live")) (EAtom (ANone (Some TInt)))))
          CSkip)))).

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

(* A run: a fetch is ordered by start, then key and value, whatever the order of the puts; a duplicate put is
   kept, the upper bound of a fetch is exclusive, an empty range reads nothing, expiry drops the windows that
   start before the oldest live time, and a later put may start before it *)
Definition q (op key : string) (start : Z) (value : string) (from until min_live : Z) :=
  vrec [("from", VInt from); ("key", vstr key); ("min_live", VInt min_live); ("op", vstr op); ("start", VInt start);
        ("until", VInt until); ("value", vstr value)].

Definition put (key : string) (start : Z) (value : string) := q "put" key start value 0 0 0.

Definition fetch (from until : Z) := q "fetch_all" "" 0 "" from until 0.

Definition expire (min_live : Z) := q "expire" "" 0 "" 0 0 min_live.

Definition window (key : string) (start : Z) (value : string) := vrec [("key", vstr key); ("start", VInt start); ("value", vstr value)].

Definition run_queries :=
  [ put "k1" 10 "a"; put "k1" 20 "b"; put "k2" 10 "c"; put "k1" 10 "a"; fetch 10 20; fetch 15 30; fetch 0 30;
    expire 15; fetch 0 100; put "k3" 5 "d"; fetch 0 10; fetch 20 20 ].

Definition expected :=
  [ VList [window "k1" 10 "a"; window "k1" 10 "a"; window "k2" 10 "c"];
    VList [window "k1" 20 "b"];
    VList [window "k1" 10 "a"; window "k1" 10 "a"; window "k2" 10 "c"; window "k1" 20 "b"];
    VList [window "k1" 20 "b"];
    VList [window "k3" 5 "d"];
    VList [] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
