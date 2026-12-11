(* Inspired by: kubernetes/client-go util/workqueue/delaying_queue.go:307 @ 96596e7a; the add at :280 and the
     insert at :386
   Motivation: client-go's delaying work queue holds each item until its ready time, in a heap ordered by
     ready time plus a map from each item to its entry, both maintained by hand. An item added with no delay
     goes to the work queue at once; one added again while it waits keeps the earlier of its two ready times.
     Each turn of the waiting loop moves the items whose ready time has come to the work queue, in order of
     ready time, and sets a timer for the least ready time left. The map keeps one entry per item; here the
     item is a declared key.
   Patterns: unique-key check on insert; update by a unique attribute; range lookup by an attribute; delete by
     a range of an attribute; min lookup by an attribute; several indexes on one table; one index maintained by
     reading another; table replaced by its indexes.
   Expected: the ready entries are the buckets of a ranged index on the ready time up to the current time,
     sorted, and taking them out restricts that index and deletes their keys from the index on item; the least
     ready time is stored in a min index, compared with the time of an item added, read off the ranged index
     after other writes, and tested first at a tick, which neither reads nor writes the others unless an item
     is ready; every write maintains all three indexes incrementally, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.FlatmapForms
  fiat2.index.ShareLookup fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl := [("data", TString); ("ready_at", TInt)].

Definition row_ty := TRecord row_tl.

Definition query_ty := TRecord [("data", TString); ("delay", TInt); ("now", TInt); ("op", TString)].

Definition out_ty := TRecord [("next", TOption TInt); ("ready", TList row_ty)].

Definition Gstore : tenv := map.put map.empty "out" (TList out_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition attr (x a : string) := EAccess (EVar x) a.

Definition ready_of_query := EBinop OPlus (field "now") (field "delay").

Definition row_of_query := ERecord [("data", field "data"); ("ready_at", ready_of_query)].

Definition is_due := EBinop OLess (field "delay") (EAtom (AInt 1)).

Definition sooner_row :=
  ERecord [("data", attr "w" "data");
           ("ready_at", EIf (EBinop OLess ready_of_query (attr "w" "ready_at")) ready_of_query (attr "w" "ready_at"))].

Definition sooner :=
  EFlatmap LikeList (ELoc "waiting") "w"
    (EBinop OCons (EIf (EBinop OEq (attr "w" "data") (field "data")) sooner_row (EVar "w")) (EAtom (ANil None))).

Definition until_now := EBinop OPlus (field "now") (EAtom (AInt 1)).

Definition is_ready := EBinop OLess (attr "w" "ready_at") until_now.

Definition sorted_where (k tbl : string) (p : expr) :=
  EFlatmap LikeList
    (ESort LikeList
       (EFlatmap LikeList (ELoc tbl) "w"
          (EIf p (EBinop OCons (ERecord [("k", EAccess (EVar "w") k); ("v", EVar "w")]) (EAtom (ANil None))) (EAtom (ANil None)))))
    "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil None))).

Definition still_waiting := flatmap_filter_list (ELoc "waiting") "w" (EUnop ONot is_ready) "w" None None.

Definition least (l : expr) :=
  EFold l (EAtom (ANone None)) "v" "acc"
    (EOptMatch (EVar "acc") (EUnop OSome (EVar "v")) "x" (EIf (EBinop OLess (EVar "v") (EVar "x")) (EUnop OSome (EVar "v")) (EVar "acc"))).

Definition next := least (EFlatmap LikeList (ELoc "waiting") "w" (EBinop OCons (attr "w" "ready_at") (EAtom (ANil None)))).

Definition now_ready := EBinop OCons row_of_query (EAtom (ANil (Some row_ty))).

(* table waiting : list {data: string, ready_at: int} where unique(data) in
   for q in queries:
     switch q.op:
       'add_after':
         if q.delay < 1 then out <~ {next: least([w.ready_at | w <- waiting]), ready: [r]}
         else
           waiting := [if w.data == q.data then sooner(w) else w | w <- waiting];
           waiting := r :: waiting
       'tick':
         let ready = [p.v | p <- sort([{k: w.ready_at, v: w} | w <- waiting, w.ready_at < q.now + 1])] in
         waiting := [w | w <- waiting, !(w.ready_at < q.now + 1)];
         out <~ {next: least([w.ready_at | w <- waiting]), ready: ready}
   where r = {data: q.data, ready_at: q.now + q.delay},
         sooner(w) = {data: w.data, ready_at: if r.ready_at < w.ready_at then r.ready_at else w.ready_at},
         least(l) = fold(l, none, (acc, v) -> match acc with none -> some(v) | some x -> if v < x then some(v) else acc) *)
Definition source : scommand :=
  SLetConstrained "waiting" row_ty [("_r", unique_cond "waiting" ["data"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add_after")
          (SIf is_due (SAssign "out" (EBinop OCons (ERecord [("next", next); ("ready", now_ready)]) (ELoc "out")) SSkip)
             (SSeq (SAssign "waiting" sooner SSkip) (SAssign "waiting" (EBinop OCons row_of_query (ELoc "waiting")) SSkip)))
       (SIf (op_is "tick")
          (SLet (sorted_where "ready_at" "waiting" is_ready) "ready"
             (SSeq (SAssign "waiting" still_waiting SSkip)
                (SAssign "out" (EBinop OCons (ERecord [("next", next); ("ready", EVar "ready")]) (ELoc "out")) SSkip)))
          SSkip))).

Definition annotated :=
  {| program := source;
     indexes := [("waiting", [UniqIdx ["data"]; RangeIdx "ready_at"; MinIdx "ready_at"])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "waiting") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 i2 : expr) :=
  CAssign "waiting" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2)])]).

Definition key_guard :=
  ELet row_of_query "_pk_row"
    (EBinop OEq
       (EOptMatch (EBinop OLookup (idx_at "idx0") (EAccess (EVar "_pk_row") "data")) (EAtom (AEmptyBag None)) "_r"
          (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")))
       (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition by_item (tag : string) (x : string) (body : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "data")) (idx_at tag) x (ELet (idx_at tag) "_acc" body).

Definition up_to_now := ETernop ODictRange (idx_at "idx1") (EAtom (ANone (Some TInt))) (EUnop OSome until_now).

(* Whether some item is ready: the least ready time has come *)
Definition some_ready :=
  EOptMatch (idx_at "idx2") (EAtom (ABool false)) "_m" (EBinop OLess (EVar "_m") until_now).

Definition ready_rows (t : option type) :=
  EIf some_ready (EFlatmap LikeBag (EUnop ODictValues up_to_now) "_b" (EVar "_b")) (EAtom (AEmptyBag t)).

Definition later := ETernop ODictRange (idx_at "idx1") (EUnop OSome until_now) (EAtom (ANone (Some TInt))).

Definition least_with (r : expr) :=
  ELet (EAccess r "ready_at") "_new"
    (EOptMatch (idx_at "idx2") (EUnop OSome (EVar "_new")) "_m"
       (EIf (EBinop OLess (EVar "_new") (EVar "_m")) (EUnop OSome (EVar "_new")) (EUnop OSome (EVar "_m")))).

Definition sorted_ready :=
  EFlatmap LikeList
    (ESort LikeBag
       (flatmap_proj_bag (ready_rows None) "w" (ERecord [("k", attr "w" "ready_at"); ("v", EVar "w")])
          (Some (TRecord [("k", TInt); ("v", row_ty)]))))
    "p" (EBinop OCons (attr "p" "v") (EAtom (ANil row_t))).


(* The indexes after a write that leaves the ranged index d, which the cleanup computes once, as _updated *)
Definition idxs_after (i0 d : expr) :=
  ELet d "_updated" (ERecord [("idx0", i0); ("idx1", EVar "_updated"); ("idx2", EUnop ODictMinKey (EVar "_updated"))]).

(* let mut waiting = {idx0 = unique_index(data), idx1 = range_index(ready_at), idx2 = min_index(ready_at)} in
   for q in queries:
     switch q.op:
       'add_after':
         if q.delay < 1 then out <~ {next: idx2, ready: [r]}
         else
           let found = idx0[q.data] in
           let d = match found with none -> idx1 | some w -> idx1[w.ready_at -= {|w|}][sooner(w).ready_at += {|sooner(w)|}] in
           idx0, idx1, idx2 := match found with none -> idx0 | some w -> idx0[w.data := sooner(w)], d, minkey(d);
           if bag(idx0[q.data]) == {||} then
             idx0, idx1, idx2 := idx0[r.data := r], idx1[r.ready_at += {|r|}],
                                 match idx2 with none -> some(r.ready_at) | some m -> some(min(r.ready_at, m))
       'tick':
         let ready = [p.v | p <- list({| {k: w.ready_at, v: w} | w <- ready_rows |})] in
         if some_ready then
           let d = idx1[q.now + 1 ..) in
           idx0, idx1, idx2 := fold(list(ready_rows), idx0, (d', r) -> d' - r.data), d, minkey(d);
         out <~ {next: idx2, ready: ready}
   where r and sooner(w) are as in the source,
         some_ready = match idx2 with none -> false | some m -> m < q.now + 1,
         ready_rows = if some_ready then {| r | b <- values(idx1[.. q.now + 1)), r <- b |} else {||} *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["data"] (EAtom (ANil row_t)));
                               ("idx1", dict_fold Ranged "ready_at" (EAtom (ANil row_t)));
                               ("idx2", EACIFold AGMin (flatmap_proj_set (EAtom (AEmptySet row_t)) "_tup" (attr "_tup" "ready_at") None))])])
    "waiting"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", dict_ty Ranged TInt row_tl); ("idx2", TOption TInt)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add_after"
          (CIf is_due
             (CAssign "out" (EBinop OCons (ERecord [("next", idx_at "idx2"); ("ready", now_ready)]) (ELoc "out")))
          (CSeq
             (CAssign "waiting"
                (ERecord [("idx", let found := EBinop OLookup (idx_at "idx0") (field "data") in
                                  ELet found "_found" (share found "_found" (idxs_after
                                    (by_item "idx0" "_r" (ELet (ELet (EVar "_r") "w" sooner_row) "_tup" (uniq_body ["data"] "_tup" "_acc")))
                                    (by_item "idx1" "_tup" (dict_update_body "ready_at" "w" sooner_row)))))]))
             (CIf key_guard
                (write (insert_into "idx0" (uniq_body ["data"] "_tup" "_acc"))
                   (insert_into "idx1" (dict_body "ready_at" "_tup" "_acc" "_b" None))
                   (least_with row_of_query))
                CSkip)))
       (dispatch "tick"
          (CLet sorted_ready "ready"
             (CSeq
                (CIf some_ready
                   (CAssign "waiting"
                      (ERecord [("idx", idxs_after
                         (EFold (ESort LikeBag (ready_rows row_t)) (idx_at "idx0") "_tup" "_acc" (uniq_remove_body ["data"])) later)]))
                   CSkip)
                (CAssign "out"
                   (EBinop OCons (ERecord [("next", idx_at "idx2"); ("ready", EVar "ready")]) (ELoc "out")))))
          CSkip))).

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

(* A run: an item added again keeps the earlier of its ready times; a tick takes out the entries due up to now,
   two at the same time included, in order of ready time and then of item, and reports the least ready time
   left, or none; an item added with no delay goes out at once, leaving the table as it is, so an item waiting
   for later still goes out then; a taken item can be added again *)
Definition q (op data : string) (now delay : Z) :=
  vrec [("data", vstr data); ("delay", VInt delay); ("now", VInt now); ("op", vstr op)].

Definition add_after (data : string) (now delay : Z) := q "add_after" data now delay.

Definition tick (now : Z) := q "tick" "" now 0.

Definition entry (data : string) (ready_at : Z) := vrec [("data", vstr data); ("ready_at", VInt ready_at)].

Definition turn (next : option Z) (ready : list value) :=
  vrec [("next", VOption (option_map VInt next)); ("ready", VList ready)].

Definition run_queries :=
  [ add_after "a" 0 10; add_after "b" 0 5; add_after "a" 1 19; add_after "c" 1 6; add_after "b" 1 2; tick 2; tick 7;
    add_after "d" 7 3; add_after "e" 7 0; add_after "a" 8 0; tick 9; tick 10; add_after "b" 10 5; tick 100 ].

Definition expected :=
  [ turn (Some 3%Z) []; turn (Some 10%Z) [entry "b" 3; entry "c" 7]; turn (Some 10%Z) [entry "e" 7];
    turn (Some 10%Z) [entry "a" 8]; turn (Some 10%Z) [];
    turn None [entry "a" 10; entry "d" 10]; turn None [entry "b" 15] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
