Require Import fiat2.Language fiat2.TypeSystem fiat2.Invariant fiat2.constraint.Surface
  fiat2.constraint.KeyCheck fiat2.constraint.GuardRules.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition tenv := SortedListString.map type.

Definition row_ty := TRecord [("age", TInt); ("id", TInt)].

Definition age_pos := EBinop OLess (EAtom (AInt 0)) (EAccess (EVar "u") "age").

Definition users_decls : list (string * expr) :=
  [ ("_r", unique_cond "users" ["id"] row_ty); ("u", age_pos) ].

Definition new_row := ERecord [("age", EAtom (AInt 30)); ("id", EAtom (AInt 7))].

Definition insert := EBinop OCons new_row (ELoc "users").

Definition delete :=
  EFlatmap LikeList (ELoc "users") "x"
    (EIf (EBinop OLess (EAccess (EVar "x") "id") (EAtom (AInt 7)))
       (EBinop OCons (EVar "x") (EAtom (ANil None)))
       (EAtom (ANil None))).

Definition prog : scommand :=
  SLetConstrained "users" row_ty users_decls
    (SSeq (SAssign "users" insert SSkip) (SAssign "users" delete SSkip)).

Definition rewritten : command :=
  fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty (elab nil prog).

Example elab_prog :
  elab nil prog =
    CLetMut (EAtom (ANil (Some row_ty))) "users" (Some (TList row_ty)) (decl_invs "users" users_decls)
      (CSeq (CIf (guards "users" insert (decl_invs "users" users_decls)) (CAssign "users" insert) CSkip)
         (CIf (guards "users" delete (decl_invs "users" users_decls)) (CAssign "users" delete) CSkip)).
Proof. reflexivity. Qed.

Example rewritten_prog :
  rewritten =
    CLetMut (EAtom (ANil (Some row_ty))) "users" (Some (TList row_ty)) (decl_invs "users" users_decls)
      (CSeq
         (CIf (EBinop OAnd (unique_guard_let "users" ["id"] new_row)
                 (EBinop OAnd (ELet new_row "u" age_pos) (EAtom (ABool true))))
            (CAssign "users" insert) CSkip)
         (CIf (EBinop OAnd (EAtom (ABool true))
                 (EBinop OAnd (EAtom (ABool true)) (EAtom (ABool true))))
            (CAssign "users" delete) CSkip)).
Proof. reflexivity. Qed.

Definition users_decls_unannotated : list (string * expr) :=
  [ ("_r", erase_annot (unique_cond "users" ["id"] row_ty)); ("u", age_pos) ].

Definition prog_unannotated : scommand :=
  SLetConstrained "users" row_ty users_decls_unannotated
    (SSeq (SAssign "users" insert SSkip) (SAssign "users" delete SSkip)).

Definition delete_annotated :=
  EFlatmap LikeList (ELoc "users") "x"
    (EIf (EBinop OLess (EAccess (EVar "x") "id") (EAtom (AInt 7)))
       (EBinop OCons (EVar "x") (EAtom (ANil (Some row_ty))))
       (EAtom (ANil (Some row_ty)))).

Example rewritten_after_typecheck :
  match typecheck (tenv := tenv) map.empty map.empty (elab nil prog_unannotated) with
  | Success c => Some (fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty c)
  | Failure _ => None
  end =
    Some (CLetMut (EAtom (ANil (Some row_ty))) "users" (Some (TList row_ty))
            (decl_invs "users" users_decls_unannotated)
            (CSeq
               (CIf (EBinop OAnd (unique_guard_let "users" ["id"] new_row)
                       (EBinop OAnd (ELet new_row "u" age_pos) (EAtom (ABool true))))
                  (CAssign "users" insert) CSkip)
               (CIf (EBinop OAnd (EAtom (ABool true))
                       (EBinop OAnd (EAtom (ABool true)) (EAtom (ABool true))))
                  (CAssign "users" delete_annotated) CSkip))).
Proof. reflexivity. Qed.

(* A key written with other binder names is recognized too *)
Definition prog_named : scommand :=
  SLetConstrained "users" row_ty [ ("r", unique_cond_at "users" ["id"] "r" "s" None None) ]
    (SAssign "users" insert SSkip).

Example rewritten_named :
  match typecheck (tenv := tenv) map.empty map.empty (elab nil prog_named) with
  | Success c => Some (fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty c)
  | Failure _ => None
  end =
    Some (CLetMut (EAtom (ANil (Some row_ty))) "users" (Some (TList row_ty))
            [ ConstraintInv "users" nil "r" (unique_cond_at "users" ["id"] "r" "s" None None) ]
            (CIf (EBinop OAnd (unique_guard_let "users" ["id"] new_row) (EAtom (ABool true)))
               (CAssign "users" insert) CSkip)).
Proof. reflexivity. Qed.

(* An update by the key id keeps id, so only the key on email is checked *)
Definition keyed_ty := TRecord [("email", TInt); ("id", TInt)].

Definition keyed_decls : list (string * expr) :=
  [ ("_r", unique_cond "users" ["id"] keyed_ty); ("_r", unique_cond "users" ["email"] keyed_ty) ].

Definition updated_row := ERecord [("email", EAtom (AInt 9)); ("id", EAccess (EVar "x") "id")].

Definition update :=
  EFlatmap LikeList (ELoc "users") "x"
    (EBinop OCons (EIf (EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7))) updated_row (EVar "x"))
       (EAtom (ANil None))).

Definition prog_update : scommand :=
  SLetConstrained "users" keyed_ty keyed_decls (SAssign "users" update SSkip).

Example rewritten_update :
  fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty (elab nil prog_update) =
    CLetMut (EAtom (ANil (Some keyed_ty))) "users" (Some (TList keyed_ty)) (decl_invs "users" keyed_decls)
      (CIf (EBinop OAnd (EAtom (ABool true))
              (EBinop OAnd (update_guard "users" ["email"] "x" "id" (EAtom (AInt 7)) updated_row)
                 (EAtom (ABool true))))
         (CAssign "users" update) CSkip).
Proof. reflexivity. Qed.

(* An upsert by the key id puts the only row with id 7 in place of any other, so the key needs no
   check, and the condition on each row is checked on the new one only *)
Definition upsert :=
  EBinop OCons new_row
    (EFlatmap LikeList (ELoc "users") "x"
       (EIf (EUnop ONot (EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7))))
          (EBinop OCons (EVar "x") (EAtom (ANil None)))
          (EAtom (ANil None)))).

Definition prog_upsert : scommand :=
  SLetConstrained "users" row_ty users_decls (SAssign "users" upsert SSkip).

Example rewritten_upsert :
  fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty (elab nil prog_upsert) =
    CLetMut (EAtom (ANil (Some row_ty))) "users" (Some (TList row_ty)) (decl_invs "users" users_decls)
      (CIf (EBinop OAnd (EAtom (ABool true)) (EBinop OAnd (ELet new_row "u" age_pos) (EAtom (ABool true))))
         (CAssign "users" upsert) CSkip).
Proof. reflexivity. Qed.

(* A foreign key from a member's group to a group's id: an insert of a member is checked on the new
   row, an update that keeps the group needs no check, nor does an insert of a group, and a delete of
   a group is checked by a lookup of the members in it *)
Definition group_ty := TRecord [("id", TInt)].

Definition member_ty := TRecord [("gid", TOption TInt); ("id", TInt)].

Definition members_decls : list (string * expr) := [ ("_r", foreign_key_cond "groups" "id" "gid") ].

Definition add_group := EBinop OCons (ERecord [("id", EAtom (AInt 3))]) (ELoc "groups").

Definition new_member := ERecord [("gid", EUnop OSome (EAtom (AInt 3))); ("id", EAtom (AInt 7))].

Definition add_member := EBinop OCons new_member (ELoc "members").

Definition renumber :=
  EFlatmap LikeList (ELoc "members") "x"
    (EBinop OCons
       (EIf (EBinop OEq (EAccess (EVar "x") "id") (EAtom (AInt 7)))
          (ERecord [("gid", EAccess (EVar "x") "gid"); ("id", EAtom (AInt 8))]) (EVar "x"))
       (EAtom (ANil None))).

Definition delete_group :=
  EFlatmap LikeList (ELoc "groups") "g"
    (EIf (EUnop ONot (EBinop OEq (EAccess (EVar "g") "id") (EAtom (AInt 3))))
       (EBinop OCons (EVar "g") (EAtom (ANil None)))
       (EAtom (ANil None))).

Definition prog_fk : scommand :=
  SLetConstrained "groups" group_ty []
    (SLetConstrained "members" member_ty members_decls
       (SSeq (SAssign "groups" add_group SSkip)
          (SSeq (SAssign "members" add_member SSkip)
             (SSeq (SAssign "members" renumber SSkip) (SAssign "groups" delete_group SSkip))))).

Example rewritten_fk :
  fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty (elab nil prog_fk) =
    CLetMut (EAtom (ANil (Some group_ty))) "groups" (Some (TList group_ty)) []
      (CLetMut (EAtom (ANil (Some member_ty))) "members" (Some (TList member_ty)) (decl_invs "members" members_decls)
         (CSeq (CIf (EBinop OAnd (EAtom (ABool true)) (EAtom (ABool true))) (CAssign "groups" add_group) CSkip)
            (CSeq
               (CIf (EBinop OAnd (ELet new_member "_r" (foreign_key_cond "groups" "id" "gid")) (EAtom (ABool true)))
                  (CAssign "members" add_member) CSkip)
               (CSeq (CIf (EBinop OAnd (EAtom (ABool true)) (EAtom (ABool true))) (CAssign "members" renumber) CSkip)
                  (CIf (EBinop OAnd (absent_guard "members" pk_scan "gid" (EUnop OSome (EAtom (AInt 3))))
                          (EAtom (ABool true)))
                     (CAssign "groups" delete_group) CSkip))))).
Proof. reflexivity. Qed.

(* An update of a group that keeps its id needs no check of the foreign key, and one that changes it
   keeps the general check *)
Definition named_group_ty := TRecord [("id", TInt); ("name", TString)].

Definition update_group (new_id : expr) :=
  EFlatmap LikeList (ELoc "groups") "g"
    (EBinop OCons
       (EIf (EBinop OEq (EAccess (EVar "g") "id") (EAtom (AInt 3)))
          (ERecord [("id", new_id); ("name", EAtom (AString "b"))]) (EVar "g"))
       (EAtom (ANil None))).

Definition rename_group := update_group (EAccess (EVar "g") "id").

Definition renumber_group := update_group (EAtom (AInt 4)).

Definition prog_fk_update : scommand :=
  SLetConstrained "groups" named_group_ty []
    (SLetConstrained "members" member_ty members_decls
       (SSeq (SAssign "groups" rename_group SSkip) (SAssign "groups" renumber_group SSkip))).

Example rewritten_fk_update :
  fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty (elab nil prog_fk_update) =
    CLetMut (EAtom (ANil (Some named_group_ty))) "groups" (Some (TList named_group_ty)) []
      (CLetMut (EAtom (ANil (Some member_ty))) "members" (Some (TList member_ty)) (decl_invs "members" members_decls)
         (CSeq (CIf (EBinop OAnd (EAtom (ABool true)) (EAtom (ABool true))) (CAssign "groups" rename_group) CSkip)
            (CIf (guards "groups" renumber_group (decl_invs "members" members_decls))
               (CAssign "groups" renumber_group) CSkip))).
Proof. reflexivity. Qed.

(* Setting the referencing attribute to none, as before a delete of the group it refers to, needs no
   check of the foreign key, and moving members to another group keeps the general check *)
Definition regroup (gid : expr) :=
  EFlatmap LikeList (ELoc "members") "x"
    (EBinop OCons
       (EIf (EBinop OEq (EAccess (EVar "x") "gid") (EUnop OSome (EAtom (AInt 3))))
          (ERecord [("gid", gid); ("id", EAccess (EVar "x") "id")]) (EVar "x"))
       (EAtom (ANil None))).

Definition ungroup := regroup (EAtom (ANone (Some TInt))).

Definition move_group := regroup (EUnop OSome (EAtom (AInt 4))).

Definition prog_fk_clear : scommand :=
  SLetConstrained "groups" group_ty []
    (SLetConstrained "members" member_ty members_decls
       (SSeq (SAssign "members" ungroup SSkip)
          (SSeq (SAssign "groups" delete_group SSkip) (SAssign "members" move_group SSkip)))).

Example rewritten_fk_clear :
  fold_command_with_ictx (tenv := tenv) guard_rule (fun _ _ c => c) nil map.empty (elab nil prog_fk_clear) =
    CLetMut (EAtom (ANil (Some group_ty))) "groups" (Some (TList group_ty)) []
      (CLetMut (EAtom (ANil (Some member_ty))) "members" (Some (TList member_ty)) (decl_invs "members" members_decls)
         (CSeq (CIf (EBinop OAnd (EAtom (ABool true)) (EAtom (ABool true))) (CAssign "members" ungroup) CSkip)
            (CSeq
               (CIf (EBinop OAnd (absent_guard "members" pk_scan "gid" (EUnop OSome (EAtom (AInt 3))))
                       (EAtom (ABool true)))
                  (CAssign "groups" delete_group) CSkip)
               (CIf (guards "members" move_group (decl_invs "members" members_decls))
                  (CAssign "members" move_group) CSkip)))).
Proof. reflexivity. Qed.
