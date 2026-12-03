Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.TransfSound fiat2.rules.CollectionTransf.
Require Import coqutil.Map.Interface.
From Stdlib Require Import List String ZArith Permutation.

Open Scope string_scope.

Definition swap_flatmap_if_head (e : expr) :=
  (* Push potential filter construct closer to the relevant table *)
  match e with
  | EFlatmap LikeList e1 x1 (EIf p e2 (EAtom (ANil t))) =>
      if free_immut_in x1 p then e
      else EIf p (EFlatmap LikeList e1 x1 e2) (EAtom (ANil t))
  | _ => e
  end.

Section WithMap.
  Context {tenv: map.map string type} {tenv_ok: map.ok tenv}.
  Context {locals: map.map string value} {locals_ok: map.ok locals}.

  Lemma swap_flatmap_if_head_preserve_ty : forall Gstore, preserve_ty Gstore swap_flatmap_if_head.
  Proof.
    unfold preserve_ty. intros Gstore e t Genv H_Gstore H_Genv H.
    repeat destruct_subexpr.
    simpl. repeat (case_match; auto).
    repeat invert_type_of_clear.
    repeat econstructor; eauto using not_free_immut_put_ty.
  Qed.

  Lemma swap_flatmap_if_head_preserve_sem : forall Gstore (store : locals),
      preserve_sem Gstore store swap_flatmap_if_head.
  Proof.
    unfold preserve_sem. intros Gstore store e t Genv env H_Gstore H_Genv H H_str H_env.
    repeat destruct_subexpr. simpl. repeat (case_match; auto; []). simpl.
    repeat invert_type_of_clear.
    apply_type_sound e1; invert_type_of_value_clear.
    lazymatch goal with
      H: VList _ = _ |- _ => clear H
    end.
    lazymatch goal with
      H: type_of _ (map.put _ _ _) _ TBool |- _ =>
        apply not_free_immut_put_ty in H
    end; trivial.
    apply_type_sound e2_1; invert_type_of_value_clear.
    case_match; f_equal; subst.
    2:{ erewrite flat_map_eq.
        2:{ rewrite Forall_forall; intros.
            rewrite <- not_free_immut_put_sem; trivial.
            repeat rewrite_r_to_l.
            repeat rewrite_l_to_r.
            instantiate (1:=fun _ => nil).
            reflexivity. }
        clear. induction l; auto. }
    apply flat_map_eq.
    rewrite Forall_forall; intros.
    rewrite <- (not_free_immut_put_sem e2_1); trivial.
    repeat rewrite_r_to_l. reflexivity.
  Qed.

  Lemma swap_flatmap_if_head_sound : expr_rule_sound (locals:=locals) swap_flatmap_if_head.
  Proof.
    unfold expr_rule_sound; split; intros.
    1: apply swap_flatmap_if_head_preserve_ty; auto.
    eapply swap_flatmap_if_head_preserve_sem; resolve_locals_wf; eauto.
  Qed.
End WithMap.

Definition singleton (e : expr) :=
  EBinop OCons e (EAtom (ANil None)).

Lemma flat_map__flat_map : forall A B C (f : B -> list C) (g : A -> list B) l,
    flat_map f (flat_map g l) = flat_map (fun x => flat_map f (g x)) l.
Proof.
  induction l; auto. cbn.
  rewrite flat_map_app. congruence.
Qed.

(* Whether e is [x] *)
Definition is_singleton_of (x : string) (e : expr) : bool :=
  match e with
  | EBinop OCons (EVar y) (EAtom (ANil _)) => String.eqb x y
  | _ => false
  end.

Definition if_nil_into_flatmap_head (e : expr) :=
  (* Expose filter construct; a flatmap that already is a filter is left alone,
     since splitting it would only add an identity flatmap around the filter *)
  match e with
  | EFlatmap LikeList e1 x (EIf p e2 (EAtom (ANil t))) =>
      if is_singleton_of x e2 then e
      else EFlatmap LikeList (EFlatmap LikeList e1 x (EIf p (singleton (EVar x)) (EAtom (ANil None)))) x e2
  | _ => e
  end.

Section WithMap.
  Context {tenv: map.map string type} {tenv_ok: map.ok tenv}.
  Context {locals: map.map string value} {locals_ok: map.ok locals}.

  Lemma if_nil_into_flatmap_head_preserve_ty : forall Gstore, preserve_ty Gstore if_nil_into_flatmap_head.
  Proof.
    unfold preserve_ty. intros Gstore e t Genv H_Gstore H_Genv H.
    repeat destruct_subexpr.
    simpl. repeat (case_match; auto).
    repeat invert_type_of_clear.
    repeat (econstructor ; eauto with fiat2_hints).
    rewrite_map_get_put_goal. reflexivity.
  Qed.

  Lemma if_nil_into_flatmap_head_preserve_sem : forall Gstore (store : locals),
      preserve_sem Gstore store if_nil_into_flatmap_head.
  Proof.
    unfold preserve_sem. intros Gstore store e t Genv env H_Gstore H_Genv H H_str H_env.
    repeat destruct_subexpr. simpl. repeat (case_match; auto; []). simpl.
    repeat invert_type_of_clear.
    destruct (interp_expr store env e1) eqn:E_e1; auto.
    apply_type_sound e1; invert_type_of_value_clear.
    lazymatch goal with
      _: VList _ = ?x, H': ?x = _ |- _ =>
        rewrite H' in *; clear H'
    end. do_injection; clear_refl.
    f_equal; subst.
    rewrite flat_map__flat_map.
    apply flat_map_eq.
    rewrite Forall_forall; intros.
    apply_Forall_In.
    apply_type_sound e2_1; eauto with fiat2_hints. invert_type_of_value_clear.
    unfold get_local. rewrite_map_get_put_goal.
    case_match; cbn; auto.
    rewrite app_nil_r. reflexivity.
  Qed.

  Lemma if_nil_into_flatmap_head_sound : expr_rule_sound (locals:=locals) if_nil_into_flatmap_head.
  Proof.
    unfold expr_rule_sound; split; intros.
    1: apply if_nil_into_flatmap_head_preserve_ty; auto.
    eapply if_nil_into_flatmap_head_preserve_sem; resolve_locals_wf; eauto.
  Qed.
End WithMap.
