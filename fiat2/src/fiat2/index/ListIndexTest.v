Require Import fiat2.Language fiat2.TypeSystem fiat2.Invariant fiat2.constraint.Surface
  fiat2.index.IndexTransf fiat2.index.DictIndex fiat2.index.ListIndex fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("id", TInt); ("node", TString)].

Definition new_row := ERecord [("id", EAtom (AInt 7)); ("node", EAtom (AString "a"))].

Definition node_is_a := EBinop OEq (EAccess (EVar "x") "node") (EAtom (AString "a")).

Definition id_is_7 := EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7)).

(* The first row of node a, which depends on the order of the rows *)
Definition newest :=
  EFold (flatmap_filter_list (ELoc "msgs") "x" node_is_a "x" None None) (EAtom (ANone (Some row_ty))) "x" "found" (EUnop OSome (EVar "x")).

Definition prog : scommand :=
  SLetConstrained "msgs" row_ty nil
    (SSeq (SAssign "msgs" (EBinop OCons new_row (ELoc "msgs")) SSkip)
       (SSeq (SLet newest "n" SSkip)
          (SSeq (SAssign "msgs" (flatmap_filter_list (ELoc "msgs") "x" (EUnop ONot id_is_7) "x" None None) SSkip)
             (SAssign "msgs" (flatmap_filter_list (ELoc "msgs") "x" (EUnop ONot node_is_a) "x" None None) SSkip)))).

Definition compile (sc : scommand) : option command :=
  match typecheck (tenv := tenv) map.empty map.empty (elab nil sc) with
  | Success c =>
      let c := at_letmut "msgs" (fun _ c => create_idx (idx := list_idx "node") "tbl" "idx" c) (map.empty : tenv) c in
      let c := fold_command_with_ictx (tenv := tenv)
                 (fun _ _ e => list_remove_head (fun _ _ _ => false) (list_delete_head (fold_cons_head e))) (fun _ _ c => c)
                 nil map.empty c in
      let c := fold_command_with_ictx (tenv := tenv) list_lookup_rule (fun _ _ c => c) nil map.empty c in
      Some (fold_command_with_ictx (tenv := tenv) list_read_rule (fun _ _ c => c) nil map.empty c)
  | Failure _ => None
  end.

Definition tbl := EAccess (ELoc "msgs") "tbl".

Definition idx := EAccess (ELoc "msgs") "idx".

Definition row_t := Some row_ty.

Definition msgs_init := ERecord [("tbl", EAtom (ANil row_t)); ("idx", list_fold "node" (EAtom (ANil row_t)))].

Definition msgs_ty := TRecord [("idx", list_ty TString [("id", TInt); ("node", TString)]); ("tbl", TList row_ty)].

(* The insert puts the row in front of its bucket, the read of the first row of node a reads its bucket, the delete
   by id takes the scanned rows out of their buckets, and the delete by node drops the bucket *)
Example compiled :
  compile prog =
    Some (CLetMut msgs_init "msgs" (Some msgs_ty) [ IndexInv "msgs" ["tbl"] ["idx"] "_h" (list_fold "node" (EVar "_h")) ]
            (CSeq
               (CAssign "msgs"
                  (ERecord [("tbl", EBinop OCons new_row tbl);
                            ("idx", ELet idx "_acc" (ELet new_row "_tup" (list_body "node" "_tup" "_acc" "_b" None)))]))
               (CSeq
                  (CLet (EFold (EOptMatch (EBinop OLookup idx (EAtom (AString "a"))) (EAtom (ANil None)) "_b" (EVar "_b"))
                           (EAtom (ANone row_t)) "x" "found" (EUnop OSome (EVar "x")))
                     "n" CSkip)
                  (CSeq
                     (CAssign "msgs"
                        (ERecord [("tbl", flatmap_filter_list tbl "x" (EUnop ONot id_is_7) "x" row_t row_t);
                                  ("idx", EFold (flatmap_filter_list tbl "x" id_is_7 "x" row_t row_t) idx "_tup" "_acc"
                                            (list_remove_body "node" "_tup" "_acc" "_b"))]))
                     (CAssign "msgs"
                        (ERecord [("tbl", flatmap_filter_list tbl "x" (EUnop ONot node_is_a) "x" row_t row_t);
                                  ("idx", EBinop ODelete idx (EAtom (AString "a")))])))))).
Proof. reflexivity. Qed.
