(* Inspired by: jenkinsci/jenkins core/src/main/java/hudson/search/CollectionSearchIndex.java:64
     @ 81dc9a3e13a3ec4c4f74bedb772e3382b8de0760; the users at core/src/main/java/jenkins/model/Jenkins.java:2438
     and their registry at core/src/main/java/hudson/model/User.java:1106, with the find by full name at :1294
   Motivation: Jenkins' search box suggests the users whose display name, their full name, contains the typed
     token, by a scan of all users, and finds a user by id through the map by id that the user registry keeps,
     or, when no user has the token as id, the first user in id order whose full name it is, by a scan. A user
     is put into the map only if no user has its id, and removed from it when deleted. The registry keeps one
     user per id by that check; here the id is a declared key.
   Patterns: unique-key check on insert; delete by a unique attribute; point lookup by a unique attribute;
     group lookup by an attribute; substring lookup by a text attribute; several indexes on one table; table
     replaced by its indexes.
   Expected: the trigram index on the whole name is an inverted index, its buckets holding ids rather than
     users, and answers the substring read as pg_trgm answers a LIKE '%token%': a token with a trigram is
     looked up in the buckets of its trigrams, and the users of the ids in all of them are read through the
     index on id and rechecked; a token shorter than three characters, which has no trigram, scans the index
     on id; the find probes the index on id and, failing that, the index on name, sorting only the users of
     that name; every write maintains the three indexes incrementally, and the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.TrigramIndex fiat2.FlatmapForms
  fiat2.index.ShareLookup fiat2.pipeline.Pipeline fiat2.pipeline.Selector fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl := [("id", TString); ("name", TString)].

Definition row_ty := TRecord row_tl.

Definition query_ty := TRecord [("id", TString); ("name", TString); ("op", TString); ("token", TString)].

Definition answer_ty := TRecord [("row", TOption row_ty); ("suggested", TSet row_ty)].

Definition answer_fields := [("row", EAtom (ANone (Some row_ty))); ("suggested", EAtom (AEmptySet (Some row_ty)))].

Definition Gstore : tenv := map.put map.empty "out" (TList answer_ty).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition row_of_query := ERecord [("id", field "id"); ("name", field "name")].

Definition users_where (p : expr) := flatmap_filter_list (ELoc "users") "u" p "u" None None.

Definition the (l : expr) := EFold l (EAtom (ANone (Some row_ty))) "u" "found" (EUnop OSome (EVar "u")).

Definition by_id_order_where (p : expr) :=
  EFlatmap LikeList
    (ESort LikeList
       (EFlatmap LikeList (ELoc "users") "u"
          (EIf p (EBinop OCons (ERecord [("k", EAccess (EVar "u") "id"); ("v", EVar "u")]) (EAtom (ANil (Some (TRecord [("k", TString); ("v", row_ty)])))))
             (EAtom (ANil None)))))
    "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil (Some row_ty)))).

Definition found_by (by_id by_name : expr) := EOptMatch by_id by_name "u" (EUnop OSome (EVar "u")).

Definition contains_token := EBinop OStrContains (EAccess (EVar "u") "name") (field "token").

Definition emit (f : string) (e : expr) := SAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")) SSkip.

(* table users : list {id: string, name: string} where unique(id) in
   for q in queries:
     switch q.op:
       'add':     users := q{id, name} :: users
       'remove':  users := [u | u <- users, u.id != q.id]
       'find':
         out <~ {row: match the([u | u <- users, u.id == q.token]) with
                      | none -> the([p.v | p <- sort([{k: u.id, v: u} | u <- users, u.name == q.token])])
                      | some u -> some(u)}
       'suggest': out <~ {suggested: set([u | u <- users, contains(u.name, q.token)])}
   where the(l) = fold(l, none, (found, u) -> some(u)), the first of l *)
Definition source : scommand :=
  SLetConstrained "users" row_ty [("_r", unique_cond "users" ["id"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add") (SAssign "users" (EBinop OCons row_of_query (ELoc "users")) SSkip)
       (SIf (op_is "remove")
          (SAssign "users"
             (flatmap_filter_list (ELoc "users") "u" (EUnop ONot (EBinop OEq (EAccess (EVar "u") "id") (field "id"))) "u"
                None None) SSkip)
       (SIf (op_is "find")
          (emit "row"
             (found_by (the (users_where (EBinop OEq (EAccess (EVar "u") "id") (field "token"))))
                (the (by_id_order_where (EBinop OEq (EAccess (EVar "u") "name") (field "token"))))))
       (SIf (op_is "suggest") (emit "suggested" (EUnop OSetOfList (users_where contains_token)))
          SSkip))))).

Definition annotated :=
  {| program := source;
     indexes := [("users", [UniqIdx ["id"]; TriIdx "name" "id" ""; DictIdx "name"])] |}.

Example selected : select Gstore Genv source = Success annotated.
Proof. reflexivity. Qed.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "users") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 i2 : expr) := CAssign "users" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1); ("idx2", i2)])]).

Definition emitted (f : string) (e : expr) := CAssign "out" (EBinop OCons (answer answer_fields f e) (ELoc "out")).

Definition key_guard :=
  ELet row_of_query "_pk_row"
    (EBinop OEq
       (EOptMatch (EBinop OLookup (idx_at "idx0") (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None)) "_r"
          (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")))
       (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition probe :=
  ELet (EUnop OSetOfList (EUnop OTrigrams (field "token"))) "_qs"
    (EFlatmap LikeSet (EUnop OSetOfBag (EUnop ODictValues (counts (EVar "_qs") (idx_at "idx1") (counts_ann "id" (Some row_ty))))) "_e"
       (EIf (EUnop ONot (EBinop OLess (EBinop OTimes (EAccess (EVar "_e") "n") (EAtom (AInt 1)))
                           (EBinop OTimes (EAtom (AInt 1)) (EUnop OSetSize (EVar "_qs")))))
          (EOptMatch (EBinop OLookup (idx_at "idx0") (EAccess (EVar "_e") "k")) (EAtom (AEmptySet None)) "u"
             (EIf contains_token (EBinop OSetInsert (EAtom (AEmptySet None)) (EVar "u")) (EAtom (AEmptySet None))))
          (EAtom (AEmptySet None)))).

Definition by_id_order_t (b : expr) :=
  EFlatmap LikeList
    (ESort LikeBag (flatmap_proj_bag b "u" (ERecord [("k", EAccess (EVar "u") "id"); ("v", EVar "u")]) (Some (TRecord [("k", TString); ("v", row_ty)]))))
    "p" (EBinop OCons (EAccess (EVar "p") "v") (EAtom (ANil row_t))).

Definition named := EOptMatch (EBinop OLookup (idx_at "idx2") (field "token")) (EAtom (AEmptyBag None)) "_b" (EVar "_b").

Definition scan :=
  EUnop OSetOfBag (flatmap_filter_bag (EUnop ODictValues (idx_at "idx0")) "u" contains_token "u" row_t row_t).


(* A write whose lookup s the cleanup makes once, as _found *)
Definition shared_write (s : expr) (i0 i1 i2 : expr) := CAssign "users" (shared_idxs s "_found" [("idx0", i0); ("idx1", i1); ("idx2", i2)]).

(* let mut users = {idx0 = unique_index(id), idx1 = tri_index(name, id, ''), idx2 = bag_index(name)} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} then
           let r = q{id, name} in
           idx0, idx1, idx2 :=
             idx0[r.id := r],
             fold(words('', r.name), idx1, (d, w) -> fold(trigrams(pad(w)), d, (d, g) -> d[g += {r.id}])),
             idx2[r.name += {|r|}]
       'remove':
         let found = idx0[q.id] in
         idx0, idx1, idx2 :=
           idx0 - q.id,
           match found with
           | none -> idx1
           | some r -> fold(words('', r.name), idx1, (d, w) -> fold(trigrams(pad(w)), d, (d, g) -> d[g -= {r.id}])),
           match found with none -> idx2 | some r -> idx2[r.name -= {|r|}]
       'find':
         out <~ {row: match idx0[q.token] with
                      | none -> the([p.v | p <- list({| {k: u.id, v: u} | u <- idx2[q.token] ?? {||} |})])
                      | some u -> some(u)}
       'suggest':
         out <~ {suggested: if 0 < size(set(trigrams(q.token))) && words('', q.token) == [q.token]
                   then let qs = set(trigrams(q.token)) in
                        { u | c <- set(values(shared(qs, idx1))), !(c.n * 1 < 1 * size(qs)), u <- idx0[c.k], contains(u.name, q.token) }
                   else set({| u | u <- values(idx0), contains(u.name, q.token) |})}
   where shared(qs, idx1) maps each id k in the buckets of idx1 at the trigrams qs to {k: k, n: n}, with n the
           number of those buckets holding k *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t)));
                               ("idx1", tri_fold "name" "id" "" (EAtom (ANil row_t)));
                               ("idx2", dict_fold Unranged "name" (EAtom (ANil row_t)))])])
    "users"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TString row_tl); ("idx1", tri_ty TString);
                                     ("idx2", dict_ty Unranged TString row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf key_guard
             (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc")) (insert_into "idx1" (tri_body "name" "id" ""))
                (insert_into "idx2" (dict_body "name" "_tup" "_acc" "_b" None)))
             CSkip)
       (dispatch "remove"
          (shared_write (EBinop OLookup (idx_at "idx0") (field "id")) (EBinop ODelete (idx_at "idx0") (field "id"))
             (EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx1") "_r"
                (tri_remove "name" "id" "" (idx_at "idx1")))
             (EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at "idx2") "_tup"
                (ELet (idx_at "idx2") "_acc" (dict_remove_body "name" "_tup" "_acc" "_b"))))
       (dispatch "find" (emitted "row" (found_by (EBinop OLookup (idx_at "idx0") (field "token")) (the (by_id_order_t named))))
       (dispatch "suggest" (emitted "suggested" (EIf (substr_guard "" (field "token")) probe scan))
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

(* A run: a token is found inside a name and across its blank; a duplicate id is rejected; a two-letter
   token, which has no trigram, and the empty token are answered by the scan; a removed user is no longer
   suggested or found; a find by a full name gives the first user in id order having it, and a user whose id
   is the token comes first *)
Definition q (op id name token : string) := vrec [("id", vstr id); ("name", vstr name); ("op", vstr op); ("token", vstr token)].

Definition user (id name : string) := vrec [("id", vstr id); ("name", vstr name)].

Definition suggest (token : string) := q "suggest" "" "" token.

Definition run_queries :=
  [ q "add" "alice" "Alice Smith" ""; q "add" "bob" "Bob Smithers" ""; q "add" "carol" "Carol Jones" "";
    q "add" "bob" "Robert" ""; suggest "Smith"; suggest "mith"; suggest "e S"; suggest "Jo"; suggest "";
    suggest "xyz"; q "find" "" "" "carol"; q "remove" "alice" "" ""; suggest "Smith"; q "find" "" "" "alice";
    q "add" "zoe" "Carol Jones" ""; q "find" "" "" "Carol Jones"; q "remove" "carol" "" ""; q "find" "" "" "Carol Jones";
    q "add" "Carol Jones" "C. Jones" ""; q "find" "" "" "Carol Jones" ].

Definition ans := vanswer [("row", vnone); ("suggested", vset [])].

Definition expected :=
  [ ans "suggested" (vset [user "alice" "Alice Smith"; user "bob" "Bob Smithers"]);
    ans "suggested" (vset [user "alice" "Alice Smith"; user "bob" "Bob Smithers"]);
    ans "suggested" (vset [user "alice" "Alice Smith"]);
    ans "suggested" (vset [user "carol" "Carol Jones"]);
    ans "suggested" (vset [user "alice" "Alice Smith"; user "bob" "Bob Smithers"; user "carol" "Carol Jones"]);
    ans "suggested" (vset []);
    ans "row" (VOption (Some (user "carol" "Carol Jones")));
    ans "suggested" (vset [user "bob" "Bob Smithers"]);
    ans "row" vnone;
    ans "row" (VOption (Some (user "carol" "Carol Jones")));
    ans "row" (VOption (Some (user "zoe" "Carol Jones")));
    ans "row" (VOption (Some (user "Carol Jones" "C. Jones"))) ].

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
