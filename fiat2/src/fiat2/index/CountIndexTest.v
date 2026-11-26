Require Import fiat2.Language fiat2.FlatmapForms fiat2.KeyForms fiat2.index.UniqueIndex fiat2.index.CountIndex.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.

Definition rows := ELoc "requests".

Definition node_is (k : expr) := EBinop OEq (EAccess (EVar "r") "node") k.

Definition id_is (k : expr) := EBinop OEq (EAccess (EVar "r") "id") k.

Definition n1 := EAtom (AString "n1").

Definition seven := EAtom (AInt 7).

Example count_of_node :
  count_lookup_head (EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList rows) "r" (node_is n1) "r" None None)) =
    EOptMatch (EBinop OLookup (count_fold ["node"] rows) n1) (EAtom (AInt 0)) "_n" (EVar "_n").
Proof. reflexivity. Qed.

Example count_of_all :
  count_lookup_head (EACFold AGCount (EUnop OBagOfList rows)) =
    EOptMatch (EBinop OLookup (count_fold nil rows) (ERecord nil)) (EAtom (AInt 0)) "_n" (EVar "_n").
Proof. reflexivity. Qed.

Example drop_node :
  count_delete_head (count_fold ["node"] (flatmap_filter_list rows "r" (EUnop ONot (node_is n1)) "r" None None)) =
    EBinop ODelete (count_fold ["node"] rows) n1.
Proof. reflexivity. Qed.

Example drop_request :
  count_key_delete_head (count_fold ["node"] (flatmap_filter_list rows "r" (EUnop ONot (id_is seven)) "r" None None)) =
    EOptMatch (EBinop OLookup (uniq_fold ["id"] rows) seven) (count_fold ["node"] rows) "_r"
      (count_dec ["node"] (count_fold ["node"] rows) (EVar "_r")).
Proof. reflexivity. Qed.

Example drop_from_all :
  count_sub_head (count_fold nil (flatmap_filter_list rows "r" (EUnop ONot (node_is n1)) "r" None None)) =
    ELet (count_fold nil rows) "_acc"
      (count_sub (EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList rows) "r" (node_is n1) "r" None None))).
Proof. reflexivity. Qed.

(* The rules each keep to their own key: no group drop on the total, no key-based drop on its own key *)
Example no_group_drop_on_all :
  let e := count_fold nil (flatmap_filter_list rows "r" (EUnop ONot (node_is n1)) "r" None None) in count_delete_head e = e.
Proof. reflexivity. Qed.

Example no_key_drop_on_key :
  let e := count_fold ["node"] (flatmap_filter_list rows "r" (EUnop ONot (node_is n1)) "r" None None) in
  count_key_delete_head e = e.
Proof. reflexivity. Qed.
