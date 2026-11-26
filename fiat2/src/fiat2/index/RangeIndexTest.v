Require Import fiat2.Language fiat2.FlatmapForms fiat2.index.DictIndex fiat2.index.RangeIndex.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition rows := ELoc "users".

Definition age_below (n : Z) := EBinop OLess (EAccess (EVar "x") "age") (EAtom (AInt n)).

Definition age_from (n : Z) := EUnop ONot (age_below n).

Definition two_sided := EBinop OAnd (age_from 18) (age_below 65).

Example read_upper :
  range_read_head (flatmap_filter_bag (EUnop OBagOfList rows) "x" (age_below 18) "x" None None) =
    EFlatmap LikeBag
      (EUnop ODictValues
         (ETernop ODictRange (dict_fold Ranged "age" rows) (EAtom (ANone (Some TInt))) (EUnop OSome (EAtom (AInt 18)))))
      "_b" (EVar "_b").
Proof. reflexivity. Qed.

Example keep_range :
  range_write_head (dict_fold Ranged "age" (flatmap_filter_list rows "x" two_sided "x" None None)) =
    ETernop ODictRange (dict_fold Ranged "age" rows) (EUnop OSome (EAtom (AInt 18))) (EUnop OSome (EAtom (AInt 65))).
Proof. reflexivity. Qed.

Example drop_range :
  range_write_head (dict_fold Ranged "age" (flatmap_filter_list rows "x" (EUnop ONot two_sided) "x" None None)) =
    ETernop ODictRangeDelete (dict_fold Ranged "age" rows) (EUnop OSome (EAtom (AInt 18))) (EUnop OSome (EAtom (AInt 65))).
Proof. reflexivity. Qed.

Example other_attr :
  let e := dict_fold Ranged "id" (flatmap_filter_list rows "x" two_sided "x" None None) in range_write_head e = e.
Proof. reflexivity. Qed.

Example unranged :
  let e := dict_fold Unranged "age" (flatmap_filter_list rows "x" two_sided "x" None None) in range_write_head e = e.
Proof. reflexivity. Qed.

Example least_age :
  min_key_head (EACIFold AGMin (flatmap_proj_set (EUnop OSetOfList rows) "x" (EAccess (EVar "x") "age") None)) =
    EUnop ODictMinKey (dict_fold Ranged "age" rows).
Proof. reflexivity. Qed.

Example least_of_other :
  let e := EACIFold AGMin (flatmap_proj_set (EUnop OSetOfList rows) "x" (EAccess (EVar "y") "age") None) in min_key_head e = e.
Proof. reflexivity. Qed.
