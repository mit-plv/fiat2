Require Import fiat2.Language fiat2.FlatmapForms fiat2.rules.SplitAnd.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition attr (x a : string) := EAccess (EVar x) a.

Definition seven := EAtom (AInt 7).

Definition rows := EUnop OBagOfList (ELoc "t").

Example split :
  split_and_head (flatmap_filter_bag rows "x" (EBinop OAnd (EBinop OEq (attr "x" "a") seven) (attr "x" "b")) "x" None None) =
    flatmap_filter_bag (flatmap_filter_bag rows "x" (EBinop OEq (attr "x" "a") seven) "x" None None) "x" (attr "x" "b")
      "x" None None.
Proof. reflexivity. Qed.

(* A range filter, whose left conjunct is not an equality, and an equality whose key reads x: left as they are *)
Example range :
  split_and_head
    (flatmap_filter_bag rows "x" (EBinop OAnd (EUnop ONot (EBinop OLess (attr "x" "a") seven)) (EBinop OLess (attr "x" "a") seven))
       "x" None None) =
    flatmap_filter_bag rows "x" (EBinop OAnd (EUnop ONot (EBinop OLess (attr "x" "a") seven)) (EBinop OLess (attr "x" "a") seven))
      "x" None None.
Proof. reflexivity. Qed.

Example key_reads_x :
  split_and_head
    (flatmap_filter_bag rows "x" (EBinop OAnd (EBinop OEq (attr "x" "a") (attr "x" "b")) (attr "x" "c")) "x" None None) =
    flatmap_filter_bag rows "x" (EBinop OAnd (EBinop OEq (attr "x" "a") (attr "x" "b")) (attr "x" "c")) "x" None None.
Proof. reflexivity. Qed.
