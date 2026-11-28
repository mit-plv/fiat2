(* Inspired by: wagtail/modelsearch modelsearch/backends/database/postgres/postgres.py:744 @ 1.3.2
   Motivation: Wagtail's search on PostgreSQL finds, for a fuzzy query, the index entries whose title has a
     word similar to it: pg_trgm's word similarity, the share of trigrams the query and a word have in
     common, at least 0.3 (:63, :744, :775), each word padded with two blanks in front and one behind
     before its trigrams are taken. Entries are added and removed as objects are saved and deleted, keyed
     by object id. The project builds a GIN trigram index on the title (enable_trigram.py), the kind of
     index pg_trgm answers such a filter from: an entry is a candidate when it has enough of the query's
     trigrams for the threshold to be reachable (gin_trgm_consistent), and each candidate is rechecked.
     Here the whole words are compared, where pg_trgm's word similarity may also match the inside of a
     word, words are separated by blanks only, the threshold is the exact 3/10, and the ranking of the
     results is left out.
   Patterns: unique-key check on insert; delete by a unique attribute; fuzzy lookup by a text attribute;
     table replaced by its indexes.
   Expected: the fuzzy lookup counts, for each key in the trigram index's buckets of the query's trigrams,
     the buckets it is in, and rechecks only the entries of the keys in enough of them, read through the
     index on id; every write maintains both indexes incrementally, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.TrigramIndex fiat2.FlatmapForms
  fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("id", TString); ("title", TString)].

Definition query_ty := TRecord [("id", TString); ("op", TString); ("qtext", TString); ("title", TString)].

Definition Gstore : tenv := map.put map.empty "out" (TList (TSet row_ty)).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("id", field "id"); ("title", field "title")].

Definition similar := sim_cond "e" "title" " " (field "qtext") 3 10 "qset" "qnum" "wd" "found" "wset" "shared".

Definition remove := flatmap_filter_list (ELoc "entries") "e" (EUnop ONot (EBinop OEq (EAccess (EVar "e") "id") (field "id"))) "e" None None.

(* table entries : list {id: string, title: string} where unique(id) in
   for q in queries:
     switch q.op:
       'add':    entries := q{id, title} :: entries
       'remove': entries := [e | e <- entries, e.id != q.id]
       'search': out <- set([e | e <- entries, similar(e.title, q.qtext)])
   where similar(t, s) =
           let qs = set(trigrams(pad(s))) in
           fold(words(' ', t), false, (f, w) -> f || let ws = set(trigrams(pad(w))) in
                                                    !(size(qs ∩ ws) * 10 < 3 * (size(qs) + size(ws) - size(qs ∩ ws)))) *)
Definition source : scommand :=
  SLetConstrained "entries" row_ty [("_r", unique_cond "entries" ["id"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add") (SAssign "entries" (EBinop OCons row_of_query (ELoc "entries")) SSkip)
       (SIf (op_is "remove") (SAssign "entries" remove SSkip)
       (SIf (op_is "search")
          (SAssign "out"
             (EBinop OCons (EUnop OSetOfList (flatmap_filter_list (ELoc "entries") "e" similar "e" None None)) (ELoc "out"))
             SSkip)
          SSkip)))).

Definition rules : list rule :=
  [ Guard; CreateIdxs "entries" [UniqIdx ["id"]; TriIdx "title" "id" " "];
    FoldCons; UniqDelete; TriDelete; AnnotateCollection; PushDownCollection; TriLookup; UniqLookup; UniqRead; TriRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("entries", "tbl")] |}.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "entries") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 : expr) := CAssign "entries" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1)])]).

Definition key_guard :=
  ELet row_of_query "_pk_row"
    (EBinop OEq
       (EOptMatch (EBinop OLookup (idx_at "idx0") (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None)) "_r"
          (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")))
       (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

(* let mut entries = {idx0 = unique_index(id), idx1 = tri_index(title, id, ' ')} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} then
           let r = q{id, title} in
           idx0, idx1 := idx0[r.id := r], fold(words(' ', r.title), idx1, (d, w) -> fold(trigrams(pad(w)), d, (d, g) -> d[g += {r.id}]))
       'remove':
         idx0, idx1 :=
           idx0 - q.id,
           match idx0[q.id] with
           | none -> idx1
           | some r -> fold(words(' ', r.title), idx1, (d, w) -> fold(trigrams(pad(w)), d, (d, g) -> d[g -= {r.id}]))
       'search':
         out <- let qs = set(trigrams(pad(q.qtext))) in
                { e | c <- set(values(shared(qs, idx1))), !(c.n * 10 < 3 * size(qs)), e <- idx0[c.k], similar(e.title, q.qtext) }
   where similar is as in the source *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t)));
                               ("idx1", tri_fold "title" "id" " " (EAtom (ANil row_t)))])])
    "entries"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString [("id", TString); ("title", TString)]);
                                     ("idx1", tri_ty TString)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf key_guard (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc")) (insert_into "idx1" (tri_body "title" "id" " ")))
             CSkip)
       (dispatch "remove"
          (write (EBinop ODelete (idx_at "idx0") (field "id"))
             (EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx1") "_r"
                (tri_remove "title" "id" " " (idx_at "idx1"))))
       (dispatch "search"
          (CAssign "out"
             (EBinop OCons
                (ELet (EUnop OSetOfList (EUnop OTrigrams (pad_expr (field "qtext")))) "_qs"
                   (EFlatmap LikeSet (EUnop OSetOfBag (EUnop ODictValues (counts (EVar "_qs") (idx_at "idx1")))) "_e"
                      (EIf (EUnop ONot (EBinop OLess (EBinop OTimes (EAccess (EVar "_e") "n") (EAtom (AInt 10)))
                                          (EBinop OTimes (EAtom (AInt 3)) (EUnop OSetSize (EVar "_qs")))))
                         (EOptMatch (EBinop OLookup (idx_at "idx0") (EAccess (EVar "_e") "k")) (EAtom (AEmptySet None)) "e"
                            (EIf similar (EBinop OSetInsert (EAtom (AEmptySet None)) (EVar "e")) (EAtom (AEmptySet None))))
                         (EAtom (AEmptySet None)))))
                (ELoc "out")))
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

(* A run, with the similarity of the query and a word as shared / (query + word - shared) trigrams:
   "postgress" (10 trigrams) matches "postgres" (9, 8 shared: 8/11) but not "postman" (8, 4 shared: 4/14,
   just under 3/10, though in enough buckets to be rechecked); "postmen" (8) matches "postman" (5/11) and
   "postgres" (4/13, just over); a duplicate id is rejected, and a removed entry is no longer found *)
Definition q (op id title qtext : string) := vrec [("id", vstr id); ("op", vstr op); ("qtext", vstr qtext); ("title", vstr title)].

Definition entry (id title : string) := vrec [("id", vstr id); ("title", vstr title)].

Definition run_queries :=
  [ q "add" "1" "postgres tuning" ""; q "add" "2" "postman guide" ""; q "add" "3" "pizza recipes" "";
    q "add" "1" "other" ""; q "search" "" "" "postgress"; q "search" "" "" "postmen"; q "search" "" "" "xyz";
    q "remove" "1" "" ""; q "search" "" "" "postmen"; q "search" "" "" "other" ].

Definition expected :=
  [ vset [entry "1" "postgres tuning"];
    vset [entry "1" "postgres tuning"; entry "2" "postman guide"];
    vset [];
    vset [entry "2" "postman guide"];
    vset [] ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
