Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.Utils fiat2.TransfSound.
Require Import coqutil.Map.Interface.
From Stdlib Require Import String List.
Local Open Scope bool_scope.

(* In a condition on the element x of a flatmap, an equality with an attribute of x is
   written with that attribute on the left:  k = x.a  ~>  x.a = k *)

Definition orient_eq (x : string) (k r : expr) : expr :=
  match r with
  | EAccess (EVar y) _ => if String.eqb x y && negb (free_immut_in x k) then EBinop OEq r k else EBinop OEq k r
  | _ => EBinop OEq k r
  end.

Fixpoint orient (x : string) (p : expr) : expr :=
  match p with
  | EBinop OAnd p1 p2 => EBinop OAnd (orient x p1) (orient x p2)
  | EBinop OEq k r => orient_eq x k r
  | _ => p
  end.

Definition orient_eq_head (e : expr) : expr :=
  match e with
  | EFlatmap tag l x (EIf p e1 e2) => EFlatmap tag l x (EIf (orient x p) e1 e2)
  | _ => e
  end.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma orient_eq_cases : forall x k r, orient_eq x k r = EBinop OEq k r \/ orient_eq x k r = EBinop OEq r k.
  Proof.
    unfold orient_eq; intros. destruct r; auto. destruct r; auto. destruct (_ && _); auto.
  Qed.

  Lemma orient_sound : forall x p (Gstore Genv : tenv) t,
      type_of Gstore Genv p t ->
      type_of Gstore Genv (orient x p) t /\
        forall (store env : locals), interp_expr store env (orient x p) = interp_expr store env p.
  Proof.
    intros x p. induction p; intros Gstore Genv t H; cbn [orient]; try (split; [ exact H | reflexivity ]).
    destruct o; try (split; [ exact H | reflexivity ]).
    1:{ inversion H; subst.
        lazymatch goal with H : type_of_binop OAnd _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H1 : type_of _ _ p1 _, H2 : type_of _ _ p2 _ |- _ =>
          destruct (IHp1 _ _ _ H1) as [ H1' E1 ]; destruct (IHp2 _ _ _ H2) as [ H2' E2 ] end.
        split; [ econstructor; [ constructor | exact H1' | exact H2' ] | ].
        intros. cbn [interp_expr]. rewrite E1, E2. reflexivity. }
    1:{ destruct (orient_eq_cases x p1 p2) as [ -> | -> ]; [ split; [ exact H | reflexivity ] | ].
        inversion H; subst.
        lazymatch goal with H : type_of_binop OEq _ _ _ |- _ => inversion H; subst; clear H end.
        split; [ econstructor; [ constructor | eassumption | eassumption ] | ].
        intros. cbn [interp_expr interp_binop]. rewrite value_eqb_sym. reflexivity. }
  Qed.

  Theorem orient_eq_head_sound : expr_transf_sound (locals := locals) orient_eq_head.
  Proof.
    unfold expr_transf_sound, orient_eq_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct e; try (split; [ exact H_e | intros; reflexivity ]).
    destruct e2; try (split; [ exact H_e | intros; reflexivity ]).
    assert (E_p : forall (store env : locals), interp_expr store env (orient x e2_1) = interp_expr store env e2_1).
    1:{ inversion H_e; subst;
        lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst end;
        lazymatch goal with H : type_of _ _ e2_1 TBool |- _ => apply (orient_sound x) in H as [ _ E ] end; exact E. }
    split.
    1:{ inversion H_e; subst;
        lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst end;
        lazymatch goal with H : type_of _ _ e2_1 TBool |- _ => apply (orient_sound x) in H as [ H' _ ] end;
        econstructor; try eassumption; constructor; assumption. }
    intros store env _ _.
    destruct tag; cbn [interp_expr]; destruct (interp_expr store env e1); try reflexivity;
      (erewrite flat_map_ext; [ reflexivity | intros v; cbv beta; rewrite E_p; reflexivity ]).
  Qed.
End WithMap.
