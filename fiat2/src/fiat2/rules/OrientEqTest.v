Require Import fiat2.Language fiat2.FlatmapForms fiat2.rules.OrientEq.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition attr (x a : string) := EAccess (EVar x) a.

Definition seven := EAtom (AInt 7).

Example flipped :
  orient_eq_head (flatmap_filter_list (ELoc "t") "x" (EBinop OEq seven (attr "x" "id")) "x" None None) =
    flatmap_filter_list (ELoc "t") "x" (EBinop OEq (attr "x" "id") seven) "x" None None.
Proof. reflexivity. Qed.

Example outer_key :
  orient_eq_head (flatmap_filter_list (ELoc "t") "x" (EBinop OEq (attr "y" "k") (attr "x" "id")) "x" None None) =
    flatmap_filter_list (ELoc "t") "x" (EBinop OEq (attr "x" "id") (attr "y" "k")) "x" None None.
Proof. reflexivity. Qed.

Example conjunction :
  orient_eq_head
    (flatmap_filter_list (ELoc "t") "x"
       (EBinop OAnd (EBinop OEq seven (attr "x" "a")) (EBinop OEq (attr "x" "b") seven)) "x" None None) =
    flatmap_filter_list (ELoc "t") "x"
      (EBinop OAnd (EBinop OEq (attr "x" "a") seven) (EBinop OEq (attr "x" "b") seven)) "x" None None.
Proof. reflexivity. Qed.

(* Neither side is free of x, or the attribute is of another variable: left as it is *)
Example both_sides :
  orient_eq_head (flatmap_filter_list (ELoc "t") "x" (EBinop OEq (attr "x" "a") (attr "x" "b")) "x" None None) =
    flatmap_filter_list (ELoc "t") "x" (EBinop OEq (attr "x" "a") (attr "x" "b")) "x" None None.
Proof. reflexivity. Qed.

Example other_var :
  orient_eq_head (flatmap_filter_list (ELoc "t") "x" (EBinop OEq seven (attr "y" "id")) "x" None None) =
    flatmap_filter_list (ELoc "t") "x" (EBinop OEq seven (attr "y" "id")) "x" None None.
Proof. reflexivity. Qed.
