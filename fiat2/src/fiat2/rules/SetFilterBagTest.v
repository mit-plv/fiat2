Require Import fiat2.Language fiat2.FlatmapForms fiat2.rules.CollectionTransf.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition id_is_7 := EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7)).

Example filtered :
  set_filter_bag_head (flatmap_filter_set (EUnop OSetOfList (ELoc "t")) "x" id_is_7 "x" None None) =
    EUnop OSetOfBag (flatmap_filter_bag (EUnop OBagOfList (ELoc "t")) "x" id_is_7 "x" None None).
Proof. reflexivity. Qed.

(* A filter that returns another variable than its element is left as it is *)
Example other_result :
  set_filter_bag_head (flatmap_filter_set (EUnop OSetOfList (ELoc "t")) "x" id_is_7 "y" None None) =
    flatmap_filter_set (EUnop OSetOfList (ELoc "t")) "x" id_is_7 "y" None None.
Proof. reflexivity. Qed.
