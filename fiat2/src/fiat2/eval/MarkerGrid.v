(* Inspired by: Leaflet/Leaflet.markercluster src/DistanceGrid.js:8 @ 541ecadab78288a35f4cecdb5e22ea0277af1391; its use at
     src/MarkerClusterGroup.js:1328, :1359-1398, :943
   Motivation: a map clusters its markers by finding, for each marker added, the closest marker within a radius
     at each zoom level (MarkerClusterGroup.js:1359-1398). The grid it asks buckets the markers by their projected
     points into square cells twice the radius wide (DistanceGrid.js:4-5, :14, :108-111), maintained by hand when
     a marker is added (:23-38) or removed (:45-69), and finds the closest marker within the radius of a point by
     scanning the 2x2 cells the radius around the point overlaps (:76-105). A marker that moves is removed and
     added again (MarkerClusterGroup.js:943-955). Here the markers are rows keyed by id with integer projected
     coordinates at one zoom level, the radius is the plugin's default of 80 pixels (:1928), a move is an update
     by id, and a lookup emits the markers at the least distance within the radius, where DistanceGrid returns
     the first of them it scans. The clustering itself and the grids of the other zoom levels are left out.
   Patterns: unique-key check on insert; delete by a unique attribute; update by a unique attribute; nearest
     lookup by a point; several indexes on one table; table replaced by its indexes.
   Expected: the lookup reads the four cells of a grid index around the point and rechecks their markers; every
     write maintains the grid and the index on id incrementally, a removal or a move finding the marker's cell
     through the index on id; the list is erased. *)

Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Invariant
  fiat2.constraint.Surface fiat2.constraint.KeyCheck fiat2.index.UniqueIndex fiat2.index.DictIndex fiat2.index.GridIndex
  fiat2.FlatmapForms fiat2.pipeline.Pipeline fiat2.eval.Run.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition tenv := SortedListString.map type.

Definition row_tl := [("id", TInt); ("x", TInt); ("y", TInt)].

Definition row_ty := TRecord row_tl.

Definition query_ty := TRecord [("id", TInt); ("op", TString); ("x", TInt); ("y", TInt)].

Definition Gstore : tenv := map.put map.empty "out" (TList (TBag row_ty)).

Definition Genv : tenv := map.put map.empty "queries" (TList query_ty).

Definition field (f : string) := EAccess (EVar "q") f.

Definition op_is (op : string) := EBinop OEq (field "op") (EAtom (AString op)).

Definition attr (x a : string) := EAccess (EVar x) a.

Definition row_of_query := ERecord [("id", field "id"); ("x", field "x"); ("y", field "y")].

Definition radius := 80%Z.

Definition dist (m : string) :=
  EBinop OPlus (sq (EBinop OMinus (attr m "x") (field "x"))) (sq (EBinop OMinus (attr m "y") (field "y"))).

Definition near := EUnop OBagOfList (flatmap_filter_list (ELoc "markers") "m" (near_cond "m" "x" "y" (field "x") (field "y") radius) "m" None None).

Definition least := EACIFold AGMin (EUnop OSetOfBag (EFlatmap LikeBag (EVar "near") "m" (EBinop OBagInsert (EAtom (AEmptyBag None)) (dist "m")))).

Definition closest := flatmap_filter_bag (EVar "near") "m" (EBinop OEq (EUnop OSome (dist "m")) (EVar "d")) "m" None None.

Definition moved := ERecord [("id", attr "m" "id"); ("x", field "x"); ("y", field "y")].

(* table markers : list {id: int, x: int, y: int} where unique(id) in
   for q in queries:
     switch q.op:
       'add':    markers := q{id, x, y} :: markers
       'remove': markers := [m | m <- markers, m.id != q.id]
       'move':   markers := [if m.id == q.id then {id: m.id, x: q.x, y: q.y} else m | m <- markers]
       'near':
         let near = bag([m | m <- markers, !(80^2 < dist(m))]) in
         let d = min(set({| dist(m) | m <- near |})) in
         out <- {| m | m <- near, some(dist(m)) == d |}
   where dist(m) = (m.x - q.x)^2 + (m.y - q.y)^2 *)
Definition source : scommand :=
  SLetConstrained "markers" row_ty [("_r", unique_cond "markers" ["id"] row_ty)]
    (SForeach (EVar "queries") "q"
       (SIf (op_is "add") (SAssign "markers" (EBinop OCons row_of_query (ELoc "markers")) SSkip)
       (SIf (op_is "remove")
          (SAssign "markers"
             (flatmap_filter_list (ELoc "markers") "m" (EUnop ONot (EBinop OEq (attr "m" "id") (field "id"))) "m" None None) SSkip)
       (SIf (op_is "move")
          (SAssign "markers"
             (EFlatmap LikeList (ELoc "markers") "m"
                (EBinop OCons (EIf (EBinop OEq (attr "m" "id") (field "id")) moved (EVar "m")) (EAtom (ANil None)))) SSkip)
       (SIf (op_is "near")
          (SLet near "near" (SLet least "d" (SAssign "out" (EBinop OCons closest (ELoc "out")) SSkip)))
          SSkip))))).

Definition rules : list rule :=
  [ Guard; CreateIdxs "markers" [UniqIdx ["id"]; GridIdx "x" "y" (2 * radius)]; UniqUpdate; FoldCons; UniqDelete; GridRemove;
    GridUpdate; AnnotateCollection; PushDownCollection; GridNear; UniqLookup; UniqRead; GridRead ].

Definition annotated := {| program := source; passes := rules; erasures := [("markers", "tbl")] |}.

Definition cs := (2 * radius)%Z.

Definition idx_at (tag : string) := EAccess (EAccess (ELoc "markers") "idx") tag.

Definition row_t := Some row_ty.

Definition dispatch (op : string) (c1 c2 : command) := CIf (op_is op) c1 c2.

Definition write (i0 i1 : expr) := CAssign "markers" (ERecord [("idx", ERecord [("idx0", i0); ("idx1", i1)])]).

Definition key_guard :=
  ELet row_of_query "_pk_row"
    (EBinop OEq
       (EOptMatch (EBinop OLookup (idx_at "idx0") (EAccess (EVar "_pk_row") "id")) (EAtom (AEmptyBag None)) "_r"
          (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r")))
       (EAtom (AEmptyBag None))).

Definition insert_into (tag : string) (body : expr) := ELet (idx_at tag) "_acc" (ELet row_of_query "_tup" body).

Definition by_id (tag x : string) (body : expr) :=
  EOptMatch (EBinop OLookup (idx_at "idx0") (field "id")) (idx_at tag) x (ELet (idx_at tag) "_acc" body).

Definition cell_key := grid_key "x" "y" cs "_tup".

Definition probe :=
  ELet (EBinop ODiv (EBinop OMinus (field "x") (EAtom (AInt radius))) (EAtom (AInt cs))) "_gx"
    (ELet (EBinop ODiv (EBinop OMinus (field "y") (EAtom (AInt radius))) (EAtom (AInt cs))) "_gy"
       (flatmap_filter_bag (EFlatmap LikeBag near_cells "_c" (cell_bucket (idx_at "idx1")))
          "m" (near_cond "m" "x" "y" (field "x") (field "y") radius) "m" row_t row_t)).

(* let mut markers = {idx0 = unique_index(id), idx1 = grid_index(x, y, 160)} in
   for q in queries:
     switch q.op:
       'add':
         if bag(idx0[q.id]) == {||} then
           let r = q{id, x, y} in idx0, idx1 := idx0[r.id := r], idx1[cell(r) += {|r|}]
       'remove': idx0, idx1 := idx0 - q.id, match idx0[q.id] with none -> idx1 | some m -> idx1[cell(m) -= {|m|}]
       'move':
         idx0, idx1 :=
           match idx0[q.id] with none -> idx0 | some m -> idx0[m.id := moved(m)],
           match idx0[q.id] with none -> idx1 | some m -> idx1[cell(m) -= {|m|}][cell(moved(m)) += {|moved(m)|}]
       'near':
         let gx = (q.x - 80) / 160 in
         let gy = (q.y - 80) / 160 in
         let near = {| m | m <- {| m | c <- cells, m <- idx1[c] ?? {||} |}, !(80^2 < dist(m)) |} in
         let d = min(set({| dist(m) | m <- near |})) in
         out <- {| m | m <- near, some(dist(m)) == d |}
   where dist(m) = (m.x - q.x)^2 + (m.y - q.y)^2, moved(m) = {id: m.id, x: q.x, y: q.y},
         cell(r) = {cx: r.x / 160, cy: r.y / 160},
         cells = {|{cx: gx, cy: gy}, {cx: gx + 1, cy: gy}, {cx: gx, cy: gy + 1}, {cx: gx + 1, cy: gy + 1}|} *)
Definition target : command :=
  CLetMut
    (ERecord [("idx", ERecord [("idx0", uniq_fold ["id"] (EAtom (ANil row_t))); ("idx1", grid_fold "x" "y" cs (EAtom (ANil row_t)))])])
    "markers"
    (Some (TRecord [("idx", TRecord [("idx0", uniq_ty TInt row_tl); ("idx1", grid_ty row_tl)])]))
    nil
    (CForeach (EVar "queries") "q"
       (dispatch "add"
          (CIf key_guard (write (insert_into "idx0" (uniq_body ["id"] "_tup" "_acc")) (insert_into "idx1" (grid_body "x" "y" cs)))
             CSkip)
       (dispatch "remove"
          (write (EBinop ODelete (idx_at "idx0") (field "id")) (by_id "idx1" "_tup" (key_remove_body cell_key "_tup" "_acc" "_b")))
       (dispatch "move"
          (write (by_id "idx0" "_r" (ELet (ELet (EVar "_r") "m" moved) "_tup" (uniq_body ["id"] "_tup" "_acc")))
             (by_id "idx1" "_tup" (key_update_body cell_key "m" moved)))
       (dispatch "near"
          (CLet probe "near"
             (CLet (EACIFold AGMin (EUnop OSetOfBag (flatmap_proj_bag (EVar "near") "m" (dist "m") (Some TInt)))) "d"
                (CAssign "out" (EBinop OCons (flatmap_filter_bag (EVar "near") "m" (EBinop OEq (EUnop OSome (dist "m")) (EVar "d")) "m" row_t row_t)
                                  (ELoc "out")))))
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

(* A run: a duplicate id is rejected; the closest marker within the radius is found in the point's cell, across
   a cell boundary, and at negative coordinates, where the cell is rounded down; two markers at the least
   distance are both emitted; a point with no marker within the radius gives none; a moved marker is found at
   its new point only, and a removed one not at all *)
Definition q (op : string) (id x y : Z) := vrec [("id", VInt id); ("op", vstr op); ("x", VInt x); ("y", VInt y)].

Definition marker (id x y : Z) := vrec [("id", VInt id); ("x", VInt x); ("y", VInt y)].

Definition add (id x y : Z) := q "add" id x y.

Definition near_to (x y : Z) := q "near" 0 x y.

Definition run_queries :=
  [ add 1 100 100; add 2 150 120; add 3 400 400; add 1 0 0; add 4 170 10; add 5 360 400; add 6 10 10;
    near_to 130 110; near_to 150 10; near_to 380 400; near_to 1000 1000; near_to (-30) (-30);
    q "move" 2 900 900; q "move" 99 0 0; near_to 130 110; near_to 900 900;
    q "remove" 1 0 0; q "remove" 99 0 0; near_to 130 110 ]%Z.

Definition expected :=
  [ vbag [marker 2 150 120]; vbag [marker 4 170 10]; vbag [marker 3 400 400; marker 5 360 400]; vbag [];
    vbag [marker 6 10 10]; vbag [marker 1 100 100]; vbag [marker 2 900 900]; vbag [] ]%Z.

Example source_run : outputs (elab nil source) run_queries = expected.
Proof. vm_compute. reflexivity. Qed.

Example target_run : outputs target run_queries = expected.
Proof. vm_compute. reflexivity. Qed.
