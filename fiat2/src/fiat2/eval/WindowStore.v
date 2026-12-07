(* Inspired by: apache/kafka streams/src/main/java/org/apache/kafka/streams/state/internals/InMemoryWindowStore.java:78
     @ 995cfcf9; reads at :274, :398 and retention at :637; the read of a stream-stream join at
     streams/.../kstream/internals/KStreamKStreamJoin.java:153
   Motivation: Kafka Streams keeps the records of a stream in a window store under the start time of their
     window, for reads of the records whose windows start in a time range, of all keys or of one, in order of
     start time, and drops the windows older than its retention period. With duplicates retained, as for the
     stream-stream joins that read a key's records in a range, every put adds a record. The original declares
     no constraint on the records, and neither does the example.
   Patterns: range lookup by an attribute; range lookup with a further condition; delete by a range of an
     attribute; table replaced by its indexes.
   Expected: the records are indexed as the original keeps them, by start time and then by key; a range
     lookup reads the buckets of the inner dictionaries in the range and sorts their records, the one by key
     reading only the key's bucket in each; retention restricts the index to the live start times, a put
     inserts into its start time's dictionary, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant fiat2.constraint.Surface
  fiat2.index.DictIndex fiat2.index.NestIndex fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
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

Definition of_key := EBinop OAnd in_window (EBinop OEq (EAccess (EVar "w") "key") (field "key")).

Definition live := flatmap_filter_list (ELoc "windows") "w" (EUnop ONot (start_before (field "min_live"))) "w" None None.

Definition sorted_where (k tbl : string) (p : expr) :=
  EFlatmap LikeList
    (ESort LikeList
       (EFlatmap LikeList (ELoc tbl) "w"
          (EIf p (EBinop OCons (ERecord [("k", EAccess (EVar "w") k); ("v", EVar "w")]) (EAtom (ANil None))) (EAtom (ANil None)))))
    "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil None))).

Definition emit (e : expr) := SAssign "out" (EBinop OCons e (ELoc "out")) SSkip.

(* table windows : list {key: string, start: int, value: string} in
   for q in queries:
     switch q.op:
       'put':       windows := q{key, start, value} :: windows
       'fetch_all': out <- [p.v | p <- sort([{k: w.start, v: w} | w <- windows, !(w.start < q.from) && w.start < q.until])]
       'fetch':
         out <- [p.v | p <- sort([{k: w.start, v: w} | w <- windows, (!(w.start < q.from) && w.start < q.until) && w.key == q.key])]
       'expire':    windows := [w | w <- windows, !(w.start < q.min_live)] *)
Definition source : scommand :=
  SLetConstrained "windows" row_ty nil
    (SForeach (EVar "queries") "q"
       (SIf (op_is "put") (SAssign "windows" (EBinop OCons row_of_query (ELoc "windows")) SSkip)
       (SIf (op_is "fetch_all")
          (emit (sorted_where "start" "windows" in_window))
       (SIf (op_is "fetch") (emit (sorted_where "start" "windows" of_key))
       (SIf (op_is "expire") (SAssign "windows" live SSkip)
          SSkip))))).

Definition annotated :=
  {| program := source;
     indexes := [("windows", [NestIdx "start" "key"])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx := EAccess (EAccess (ELoc "windows") "idx") "idx0".

Definition row_t := Some row_ty.

Definition write (i : expr) := CAssign "windows" (ERecord [("idx", ERecord [("idx0", i)])]).

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition inner_in_range := EUnop ODictValues (ETernop ODictRange idx (EUnop OSome (field "from")) (EUnop OSome (field "until"))).

Definition in_range := EFlatmap LikeBag inner_in_range "_d" (EFlatmap LikeBag (EUnop ODictValues (EVar "_d")) "_b" (EVar "_b")).

Definition key_in_range :=
  EFlatmap LikeBag inner_in_range "_d" (EOptMatch (EBinop OLookup (EVar "_d") (field "key")) (EAtom (AEmptyBag None)) "_b" (EVar "_b")).

Definition sorted_t (b : expr) :=
  EFlatmap LikeList
    (ESort LikeBag (flatmap_proj_bag b "w" (ERecord [("k", EAccess (EVar "w") "start"); ("v", EVar "w")]) (Some (TRecord [("k", TInt); ("v", row_ty)]))))
    "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil row_t))).

(* let mut windows = {idx0 = nested_index(start, key)} in
   for q in queries:
     switch q.op:
       'put':       let r = q{key, start, value} in idx0 := idx0[r.start := (idx0[r.start] ?? {})[r.key += {|r|}]]
       'fetch_all': out <- [p.v | p <- list({| {k: w.start, v: w} | w <- in_range |})]
       'fetch':     out <- [p.v | p <- list({| {k: w.start, v: w} | w <- key_in_range |})]
       'expire':    idx0 := idx0[q.min_live ..)
   where in_range = {| r | d <- values(idx0[q.from .. q.until)), b <- values(d), r <- b |},
         key_in_range = {| r | d <- values(idx0[q.from .. q.until)), r <- d[q.key] ?? {||} |} *)
Definition target : command :=
  CLetMut (ERecord [("idx", ERecord [("idx0", nest_fold "start" "key" (EAtom (ANil row_t)))])]) "windows"
    (Some (TRecord [("idx", TRecord [("idx0", nest_ty TInt TString [("key", TString); ("start", TInt); ("value", TString)])])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "put" (write (ELet idx "_acc" (ELet row_of_query "_tup" (nest_body "start" "key"))))
       (dispatch "fetch_all" (CAssign "out" (EBinop OCons (sorted_t in_range) (ELoc "out")))
       (dispatch "fetch" (CAssign "out" (EBinop OCons (sorted_t key_in_range) (ELoc "out")))
       (dispatch "expire" (write (ETernop ODictRange idx (EUnop OSome (field "min_live")) (EAtom (ANone (Some TInt)))))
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
    apply tenv_wf_step; try apply tenv_wf_empty; apply type_wf_comp_sound; reflexivity.
Qed.

(* A run: a fetch is ordered by start, then key and value, whatever the order of the puts; a duplicate put is
   kept, the upper bound of a fetch is exclusive, a fetch by key reads the key's records in the range, an empty
   range reads nothing, expiry drops the windows that start before the oldest live time, and a later put may
   start before it *)
Definition q (op key : string) (start : Z) (value : string) (from until min_live : Z) :=
  vrec [("from", VInt from); ("key", vstr key); ("min_live", VInt min_live); ("op", vstr op); ("start", VInt start);
        ("until", VInt until); ("value", vstr value)].

Definition put (key : string) (start : Z) (value : string) := q "put" key start value 0 0 0.

Definition fetch (from until : Z) := q "fetch_all" "" 0 "" from until 0.

Definition fetch_key (key : string) (from until : Z) := q "fetch" key 0 "" from until 0.

Definition expire (min_live : Z) := q "expire" "" 0 "" 0 0 min_live.

Definition window (key : string) (start : Z) (value : string) := vrec [("key", vstr key); ("start", VInt start); ("value", vstr value)].

Definition run_queries :=
  [ put "k1" 10 "a"; put "k1" 20 "b"; put "k2" 10 "c"; put "k1" 10 "a"; fetch 10 20; fetch 15 30; fetch 0 30;
    fetch_key "k1" 10 30; fetch_key "k2" 15 30; expire 15; fetch 0 100; fetch_key "k1" 0 100; put "k3" 5 "d"; fetch 0 10; fetch 20 20 ].

Definition expected :=
  [ VList [window "k1" 10 "a"; window "k1" 10 "a"; window "k2" 10 "c"];
    VList [window "k1" 20 "b"];
    VList [window "k1" 10 "a"; window "k1" 10 "a"; window "k2" 10 "c"; window "k1" 20 "b"];
    VList [window "k1" 10 "a"; window "k1" 10 "a"; window "k1" 20 "b"];
    VList [];
    VList [window "k1" 20 "b"];
    VList [window "k1" 20 "b"];
    VList [window "k3" 5 "d"];
    VList [] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
