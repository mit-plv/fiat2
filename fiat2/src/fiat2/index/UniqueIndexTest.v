Require Import fiat2.Language fiat2.TypeSystem fiat2.Invariant fiat2.constraint.Surface
  fiat2.constraint.KeyCheck fiat2.constraint.GuardRules fiat2.index.IndexTransf fiat2.index.IndexUtils fiat2.index.UniqueIndex
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("age", TInt); ("id", TInt)].

Definition key := erase_annot (unique_cond "users" ["id"] row_ty).

Definition id_is_7 := EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7)).

Definition found := flatmap_filter_list (ELoc "users") "x" id_is_7 "x" None None.

Definition prog : scommand :=
  SLetConstrained "users" row_ty [("_r", key)] (SLet found "found" SSkip).

Definition compile (sc : scommand) : option command :=
  match typecheck (tenv := tenv) map.empty map.empty (elab nil sc) with
  | Success c =>
      let c := at_letmut "users" (fun _ c => create_idx (idx := uniq_idx ["id"]) "tbl" "idx" c) (map.empty : tenv) c in
      let c := fold_command_with_ictx (tenv := tenv) uniq_lookup_rule (fun _ _ c => c) nil map.empty c in
      Some (fold_command_with_ictx (tenv := tenv) uniq_read_rule (fun _ _ c => c) nil map.empty c)
  | Failure _ => None
  end.

Definition tbl := EAccess (ELoc "users") "tbl".

Definition idx := EAccess (ELoc "users") "idx".

Definition users_init :=
  ERecord [("tbl", EAtom (ANil (Some row_ty))); ("idx", uniq_fold ["id"] (EAtom (ANil (Some row_ty))))].

Definition users_ty := TRecord [("idx", uniq_ty TInt [("age", TInt); ("id", TInt)]); ("tbl", TList row_ty)].

Definition users_invs :=
  [ IndexInv "users" ["tbl"] ["idx"] "_h" (uniq_fold ["id"] (EVar "_h"));
    ConstraintInv "users" ["tbl"] "_r"
      (EBinop OEq
         (EUnop OLength
            (flatmap_filter_list tbl "_r2"
               (EBinop OEq (EAccess (EVar "_r2") "id") (EAccess (EVar "_r") "id")) "_r2" None None))
         (EAtom (AInt 1))) ].

(* A list read by the key has at most one row, so the index serves it *)
Example compiled :
  compile prog =
    Some (CLetMut users_init "users" (Some users_ty) users_invs
            (CLet (EOptMatch (EBinop OLookup idx (EAtom (AInt 7))) (EAtom (ANil None)) "_r"
                     (EBinop OCons (EVar "_r") (EAtom (ANil None))))
               "found" CSkip)).
Proof. reflexivity. Qed.

(* An update by id that changes email, with keys on both: the index on email
   is the updated row inserted into the index without the row *)
Definition keyed_ty := TRecord [("email", TInt); ("id", TInt)].

Definition keyed_decls : list (string * expr) :=
  [ ("_r", erase_annot (unique_cond "users" ["id"] keyed_ty));
    ("_r", erase_annot (unique_cond "users" ["email"] keyed_ty)) ].

Definition updated_row := ERecord [("email", EAtom (AInt 9)); ("id", EAccess (EVar "x") "id")].

Definition update :=
  EFlatmap LikeList (ELoc "users") "x"
    (EBinop OCons (EIf (EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7))) updated_row (EVar "x"))
       (EAtom (ANil None))).

Definition prog_update : scommand :=
  SLetConstrained "users" keyed_ty keyed_decls (SAssign "users" update SSkip).

Definition updated_idx (sc : scommand) : option expr :=
  match typecheck (tenv := tenv) map.empty map.empty (elab nil sc) with
  | Success c =>
      let c := at_letmut "users" (fun _ c => create_idx (idx := uniq_idx ["email"]) "tbl" "idx" c) (map.empty : tenv) c in
      match fold_command_with_ictx (tenv := tenv) (fun _ _ e => e) (assign_rule uniq_update_rule) nil map.empty c with
      | CLetMut _ _ _ _ (CIf _ (CAssign _ (ERecord [_; (_, i)])) _) => Some i
      | _ => None
      end
  | Failure _ => None
  end.

Example updated :
  updated_idx prog_update = Some (delete_insert ["email"] tbl "x" "id" (EAtom (AInt 7)) updated_row).
Proof. reflexivity. Qed.

(* An update by team, with a key on id: every changed row is taken out of the index on id, then its
   new version put in *)
Definition team_ty := TRecord [("id", TInt); ("team", TInt)].

Definition in_team_3 := EBinop OEq (EAccess (EVar "x") "team") (EAtom (AInt 3)).

Definition moved_row := ERecord [("id", EAccess (EVar "x") "id"); ("team", EAtom (AInt 4))].

Definition move :=
  EFlatmap LikeList (ELoc "users") "x" (EBinop OCons (EIf in_team_3 moved_row (EVar "x")) (EAtom (ANil None))).

Definition prog_move : scommand :=
  SLetConstrained "users" team_ty [("_r", erase_annot (unique_cond "users" ["id"] team_ty))] (SAssign "users" move SSkip).

Definition moved_idx (sc : scommand) : option expr :=
  match typecheck (tenv := tenv) map.empty map.empty (elab nil sc) with
  | Success c =>
      let c := at_letmut "users" (fun _ c => create_idx (idx := uniq_idx ["id"]) "tbl" "idx" c) (map.empty : tenv) c in
      match fold_command_with_ictx (tenv := tenv) (fun _ _ e => e) (assign_rule (uniq_update_where_rule uniq_serves)) nil map.empty c with
      | CLetMut _ _ _ _ (CIf _ (CAssign _ (ERecord [_; (_, i)])) _) => Some i
      | _ => None
      end
  | Failure _ => None
  end.

Example moved :
  moved_idx prog_move =
    Some (EFold (flatmap_filter_list tbl "x" in_team_3 "x" (Some team_ty) (Some team_ty))
            (EFold (flatmap_filter_list tbl "x" in_team_3 "x" (Some team_ty) (Some team_ty)) (uniq_fold ["id"] tbl) "_tup" "_acc"
               (uniq_remove_body ["id"]))
            "_tup" "_acc" (uniq_insert_body ["id"] "x" moved_row)).
Proof. reflexivity. Qed.

(* A delete by team, with a key on id: every dropped row is taken out of the index on id *)
Definition disband := flatmap_filter_list (ELoc "users") "x" (EUnop ONot in_team_3) "x" None None.

Definition prog_disband : scommand :=
  SLetConstrained "users" team_ty [("_r", erase_annot (unique_cond "users" ["id"] team_ty))] (SAssign "users" disband SSkip).

Definition disbanded_idx (sc : scommand) : option expr :=
  match typecheck (tenv := tenv) map.empty map.empty (elab nil sc) with
  | Success c =>
      let c := at_letmut "users" (fun _ c => create_idx (idx := uniq_idx ["id"]) "tbl" "idx" c) (map.empty : tenv) c in
      match fold_command_with_ictx (tenv := tenv) (uniq_delete_where_rule uniq_serves) (fun _ _ c => c) nil map.empty c with
      | CLetMut _ _ _ _ (CIf _ (CAssign _ (ERecord [_; (_, i)])) _) => Some i
      | _ => None
      end
  | Failure _ => None
  end.

Example disbanded :
  disbanded_idx prog_disband =
    Some (EFold (flatmap_filter_list tbl "x" in_team_3 "x" (Some team_ty) (Some team_ty)) (uniq_fold ["id"] tbl) "_tup" "_acc"
            (uniq_remove_body ["id"])).
Proof. reflexivity. Qed.

(* A scan of a table with a stored index on its key reads the index's values *)
Definition everyone := EUnop OBagOfList (ELoc "users").

Definition prog_scan : scommand := SLetConstrained "users" row_ty [("_r", key)] (SLet everyone "all" SSkip).

Definition scanned (sc : scommand) : option command :=
  match typecheck (tenv := tenv) map.empty map.empty (elab nil sc) with
  | Success c =>
      let c := at_letmut "users" (fun _ c => create_idx (idx := uniq_idx ["id"]) "tbl" "idx" c) (map.empty : tenv) c in
      Some (fold_command_with_ictx (tenv := tenv) uniq_scan_rule (fun _ _ c => c) nil map.empty c)
  | Failure _ => None
  end.

Example scan_values :
  scanned prog_scan = Some (CLetMut users_init "users" (Some users_ty) users_invs (CLet (EUnop ODictValues idx) "all" CSkip)).
Proof. reflexivity. Qed.
