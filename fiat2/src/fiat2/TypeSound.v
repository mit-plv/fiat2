Require Import fiat2.Value fiat2.Language fiat2.Interpret fiat2.TypeSystem.
Require Import coqutil.Map.Interface.
Require Import coqutil.Datatypes.Result.
Import ResultMonadNotations.
From Stdlib Require Import ZArith String List Sorted Permutation.

Ltac case_match' c :=
  lazymatch c with
  | context [match ?c' with _ => _ end] => case_match' c'
  | _ =>
      let E := fresh "E" in
      destruct c eqn:E
  end.
Ltac case_match :=
  match goal with
  | |- context [ match ?e with
                 | _ => _
                 end ] => case_match' e
  end.

Ltac destruct_match_hyp :=
  lazymatch goal with
    H: context[match ?x with _ => _ end] |- _ =>
      let E := fresh "E" in
      destruct x eqn:E end.

Section WithWord.

  Section WithMap.
    Context {tenv: map.map string type} {tenv_ok: map.ok tenv}.
    Context {locals: map.map string value} {locals_ok: map.ok locals}.

    Local Coercion is_true : bool >-> Sortclass.

    Definition tenv_wf (G : tenv) := forall x t, map.get G x = Some t -> type_wf t.

    Lemma tenv_wf_step : forall G t, tenv_wf G -> type_wf t -> forall x, tenv_wf (map.put G x t).
    Proof.
      unfold tenv_wf; intros. destruct (String.eqb x x0) eqn:E.
      - rewrite eqb_eq in *; subst. rewrite map.get_put_same in *.
        injection H1; intro; subst; auto.
      - rewrite eqb_neq in *. rewrite map.get_put_diff in *; eauto.
    Qed.

    Ltac invert_type_wf :=
      lazymatch goal with
      | H: type_wf (TList ?t) |- type_wf ?t => inversion H; clear H; subst
      | H: type_wf (TBag ?t) |- type_wf ?t => inversion H; clear H; subst
      | H: type_wf (TSet ?t) |- type_wf ?t => inversion H; clear H; subst
      | H: type_wf (TOption ?t) |- type_wf ?t => inversion H; clear H; subst
      | H: type_wf (TDict _ ?t _) |- type_wf ?t => inversion H; clear H; subst
      | H: type_wf (TDict _ _ ?t) |- type_wf ?t => inversion H; clear H; subst
      | H: type_wf (TRecord ?tl) |- Forall type_wf (List.map snd ?tl) => inversion H; clear H; subst
      end.

    Ltac apply_type_of__type_wf_IH_goal :=
      lazymatch goal with
        IH: _ -> type_wf ?t |- type_wf ?t => apply IH
      end.

    Ltac apply_type_of__type_wf_IH_hyp :=
      lazymatch goal with
      | IH: ?c -> _, H: ?c |- _ =>
          let H' := fresh "H'" in
          apply IH in H as H'; clear IH
      | H: _ -> type_wf ?x |- type_wf ?x =>
          eapply H
      end.

    Lemma type_of__type_wf : forall Gstore Genv e t,
        tenv_wf Gstore ->
        tenv_wf Genv ->
        type_of Gstore Genv e t ->
        type_wf t.
    Proof.
      intros Gstore Genv e t H_store H_env H. induction H using type_of_IH; eauto.
      all: try now (inversion H; constructor; auto).
      all: try now (apply_type_of__type_wf_IH_goal;
                apply tenv_wf_step; auto;
                apply_type_of__type_wf_IH_hyp; invert_type_wf; auto).
      (* unary operators *)
      1: inversion H; repeat constructor; auto; subst;
          repeat apply_type_of__type_wf_IH_hyp; invert_type_wf; auto.
      (* binary operators *)
      1: inversion H; repeat constructor; auto; subst;
          repeat apply_type_of__type_wf_IH_hyp; invert_type_wf; auto.
      (* ternary operators *)
      1: inversion H; subst; first [ apply IHtype_of1; auto | constructor ].
      (* EACIFold *)
      1: inversion H; subst; constructor;
          first [ now constructor
                | apply_type_of__type_wf_IH_hyp; invert_type_wf; auto ].
      1:{ constructor; auto.
          + apply Permutation_map with (f := fst) in H2. eapply Permutation_NoDup; eauto.
          + apply Permutation_map with (f := snd), Permutation_sym in H2.
            rewrite Forall_forall; intros t H_in. eapply Permutation_in in H_in; eauto.
            remember (List.map snd tl) as tl2. revert H_env H1 H_in; clear; intros.
            induction H1; try apply in_nil in H_in; intuition idtac.
            inversion H_in; subst; auto. }
      1: apply IHtype_of in H_env as H_wf; inversion H_wf; subst;
      eapply Forall_access_record; eauto.
      1,2: apply_type_of__type_wf_IH_hyp; constructor; invert_type_wf; auto.
    Qed.

    Inductive type_of_value : value -> type -> Prop :=
    | TyVInt n : type_of_value (VInt n) TInt
    | TyVBool b : type_of_value (VBool b) TBool
    | TyVString s : type_of_value (VString s) TString
    | TyVOptionNone t : type_of_value (VOption None) (TOption t)
    | TyVOptionSome v t : type_of_value v t ->
                          type_of_value (VOption (Some v)) (TOption t)
    | TyVList l t : Forall (fun v => type_of_value v t) l -> type_of_value (VList l) (TList t)
    | TyVRecord l tl : NoDup (List.map fst tl) -> StronglySorted record_entry_leb tl ->
                       Forall2 (fun p tp => fst p = fst tp /\ type_of_value (snd p) (snd tp)) l tl ->
                       type_of_value (VRecord l) (TRecord tl)
    | TyVDict l dk tk tv : Forall (fun p => type_of_value (fst p) tk /\ type_of_value (snd p) tv) l ->
                        NoDup (List.map fst l) -> StronglySorted dict_entry_leb l ->
                        type_of_value (VDict l) (TDict dk tk tv)
    | TyVBag l t : NoDup (List.map fst l) -> StronglySorted bag_entry_leb l ->
                   Forall (fun p => Nat.lt 0 (snd p)) l ->
                   Forall (fun p => type_of_value (fst p) t) l ->
                   type_of_value (VBag l) (TBag t)
    | TyVSet l t : NoDup l -> StronglySorted value_leb l ->
                   Forall (fun v => type_of_value v t) l ->
                   type_of_value (VSet l) (TSet t)
    | TyVUnit : type_of_value VUnit TUnit.

    Definition locals_wf (G : tenv) (E : locals) :=
      forall x t, map.get G x = Some t ->
                  match map.get E x with
                  | Some v => type_of_value v t
                  | _ => False
                  end.

    Lemma locals_wf_step : forall G E,
        locals_wf G E ->
        forall x t v,
          type_of_value v t ->
          locals_wf (map.put G x t) (map.put E x v).
    Proof.
      unfold locals_wf; intros.
      destruct (String.eqb x0 x) eqn:E_x.
      - rewrite String.eqb_eq in E_x. rewrite E_x in *.
        rewrite map.get_put_same. rewrite map.get_put_same in H1. congruence.
      - rewrite String.eqb_neq in E_x. rewrite map.get_put_diff; auto.
        rewrite map.get_put_diff in H1; auto. apply H. auto.
    Qed.

    Ltac destruct_match :=
      lazymatch goal with
      | H : (if type_eqb ?x ?y then _ else _) = _ |- _ =>
          let E := fresh "E" in
          destruct (type_eqb x y) eqn:E; try discriminate; apply type_eqb_eq in E; subst; simpl in *
      | H: (match ?x with _ => _ end) = Success _ |- _ =>
          let E := fresh "E" in
          destruct x eqn:E; try discriminate; simpl in *
      end.

    Ltac destruct_compare_types :=
      unfold compare_types in *; destruct_match; constructor.

  Ltac invert_result :=
    lazymatch goal with
    | H: Success _ = Success _ |- _ => inversion H; clear H; intros; subst
    end.

  Ltac invert_pair :=
    lazymatch goal with
    | H: (_, _) = (_, _) |- _ => inversion H; clear H; intros; subst
    end.

  Lemma atom_typechecker_sound : forall a t a',
      (synthesize_atom a = Success (t, a') -> type_of_atom a t) /\
        (analyze_atom t a = Success a' -> type_wf t -> type_of_atom a t).
  Proof.
    destruct a; split; simpl; intro.
    all: try (invert_result; constructor).
    all: try destruct_compare_types.
    1, 3, 5, 7, 9: repeat destruct_match; rewrite ?Bool.andb_true_iff in *; intuition idtac;
    invert_result; constructor; apply type_wf_comp_sound; auto using type_wf_comp_sound.
    1, 2, 4, 5: repeat destruct_match;
    [ destruct_compare_types; invert_result; invert_type_wf; auto
    | invert_result; constructor; invert_type_wf; auto ].
    1: repeat destruct_match.
    1: { destruct_compare_types; invert_type_wf; auto. }
    1: { repeat match goal with
                | H : dict_kind_beq _ _ = true |- _ =>
                    apply dict_kind_beq_eq in H; subst
                end;
         invert_result; constructor; invert_type_wf; auto. }
  Qed.

  Lemma fst_map_fst : forall (A B C : Type) (l : list (A * B)) (f : A -> B -> C),
      List.map fst (List.map (fun '(a, b) => (a, f a b)) l) = List.map fst l.
  Proof.
    induction l; auto.
    intros. destruct a. simpl. f_equal. auto.
  Qed.

  Lemma record_type_from'_sound : forall l tl el (Gstore Genv : tenv),
       Forall
         (fun p : string * expr =>
            forall (Gstore0 Genv0 : tenv) (t : type) (e' : expr),
              tenv_wf Gstore0 ->
              tenv_wf Genv0 ->
              (synthesize_expr Gstore0 Genv0 (snd p) = Success (t, e') -> type_of Gstore0 Genv0 (snd p) t) /\
                (analyze_expr Gstore0 Genv0 t (snd p) = Success e' -> type_wf t -> type_of Gstore0 Genv0 (snd p) t)) l ->
       tenv_wf Gstore ->
       tenv_wf Genv ->
       record_type_from' (map (fun '(s, e') => (s, synthesize_expr Gstore Genv e')) l) = Success (tl, el) ->
       map fst l = map fst tl /\ Forall2 (type_of Gstore Genv) (map snd l) (map snd tl) /\ NoDup (map fst l).
  Proof.
    induction l; intros.
    - simpl in *. invert_result. intuition auto. apply NoDup_nil.
    - simpl in *. repeat destruct_match. invert_result. destruct a. inversion E; subst; simpl.
      inversion H; subst. apply (IHl _ _ _ _ H6) in E2; auto. intuition idtac.
      + f_equal. auto.
      + constructor; auto. apply H5 in H4; auto.
      + constructor; auto. apply inb_false_iff. erewrite <- fst_map_fst. apply E4.
  Qed.

  Lemma NoDup_In_get_attr_type : forall tl,  NoDup (List.map fst tl) -> forall s t, In (s, t) tl -> get_attr_type tl s = t.
  Proof.
    clear. induction tl; simpl; intros.
    - intuition idtac.
    - destruct a. unfold get_attr_type; simpl. destruct (String.eqb s s0) eqn:E.
      + intuition idtac; try congruence. rewrite String.eqb_eq in E; inversion H; subst.
        assert (In s0 (List.map fst tl)).
        { clear H H3 H4 IHtl. induction tl; auto. destruct a; inversion H1; subst; simpl.
          - left; congruence.
          - right; auto. }
        intuition idtac.
      + inversion H; subst. apply IHtl; auto. destruct H0; auto.
        rewrite String.eqb_neq in E; inversion H0; congruence.
  Qed.

  Lemma Permutation_NoDup_In_get_attr_type : forall tl tl',
      Permutation tl tl' -> NoDup (List.map fst tl') ->
      forall s, In s (List.map fst tl') -> get_attr_type tl s = get_attr_type tl' s.
  Proof.
    intros.
    assert (exists t, In (s, t) tl').
    { clear H H0. induction tl'; simpl in *; intuition idtac.
      - exists (snd a). left; subst. apply surjective_pairing.
      - destruct H0 as [t Ht]. firstorder. }
    assert (NoDup (List.map fst tl)).
    { apply Permutation_map with (f := fst) in H. apply Permutation_sym in H.
      eapply Permutation_NoDup; eauto. }
    destruct H2 as [t Ht]. repeat rewrite NoDup_In_get_attr_type with (t := t); auto.
    apply Permutation_sym in H. eapply Permutation_in; eauto.
  Qed.

  Lemma In_fst : forall A B x (l : list (A * B)), In x (List.map fst l) -> exists p, In p l /\ fst p = x.
  Proof.
    induction l; simpl; intros; intuition idtac.
    - exists a. intuition fail.
    - destruct H as [p H]; exists p; intuition idtac.
  Qed.

  Lemma record_from'_sound :
    forall l tl' el Gstore Genv,
      Forall
        (fun p : string * expr =>
           forall (Gstore Genv : tenv) (t : type) (e' : expr),
             tenv_wf Gstore ->
             tenv_wf Genv ->
             (synthesize_expr Gstore Genv (snd p) = Success (t, e') -> type_of Gstore Genv (snd p) t) /\
               (analyze_expr Gstore Genv t (snd p) = Success e' -> type_wf t -> type_of Gstore Genv (snd p) t)) l ->
      tenv_wf Gstore ->
      tenv_wf Genv ->
      type_wf (TRecord tl') ->
      incl (List.map fst l) (List.map fst tl') ->
      record_from' (List.map (fun '(s, e) => (s, analyze_expr Gstore Genv (get_attr_type tl' s) e)) l) = Success el ->
      let tl := List.map (fun '(s, _) => (s, get_attr_type tl' s)) l in
      List.map fst l = List.map fst tl /\ Forall2 (type_of Gstore Genv) (List.map snd l) (List.map snd tl) /\ NoDup (List.map fst l).
  Proof.
    induction l; intros tl' el Gstore Genv H H_Gstore H_Genv H_wf H_incl H_rec.
    - simpl in *. invert_result. intuition auto. apply NoDup_nil.
    - simpl in *. repeat destruct_match. destruct a. inversion H; inversion E; subst.
      invert_result. simpl in *. intuition idtac.
      + f_equal. rewrite fst_map_fst. auto.
      + constructor.
        * eapply H2; eauto. inversion H_wf; subst.
          unfold incl in *. simpl in *. assert (In s (List.map fst tl')). { intuition auto. }
          apply In_fst in H0 as [p H0]. intuition idtac. destruct p; simpl in *; subst.
          eapply NoDup_In_get_attr_type in H1; eauto.
          apply in_map with (f := snd) in H7.
          eapply List.Forall_In in H5; eauto. subst; auto.
        * eapply IHl; eauto. unfold incl in *; intuition auto with *.
      + rewrite fst_map_fst in E2. apply inb_false_iff in E2. apply NoDup_cons; auto.
        eapply IHl with (Gstore := Gstore); eauto.
        unfold incl in *; intuition auto with *.
  Qed.

  Lemma In_Permuted : forall A (x : A) l', In x l' -> exists l, Permutation (x :: l) l'.
  Proof.
    clear. induction l'; intros.
    - apply in_nil in H; intuition fail.
    - inversion H.
      + exists l'; subst; auto.
      + apply IHl' in H0 as [l Hl]. exists (a :: l). eapply perm_trans; try apply perm_swap.
        constructor; assumption.
  Qed.

  Lemma Permutation_incl : forall A (l l' : list A), Permutation l l' -> incl l l'.
  Proof.
    intros. unfold incl; intros.
    eapply Permutation_in; eauto.
  Qed.

  Lemma double_incl_NoDup_Permuted : forall (l : list (string * expr)) (tl' : list (string * type)),
      inclb String.eqb (List.map fst l) (List.map fst tl') = true ->
      inclb String.eqb (List.map fst tl') (List.map fst l) = true ->
      NoDup (List.map fst l) ->
      length (List.map fst tl') <= length (List.map fst l) ->
      Permutation (List.map (fun '(s, _) => (s, get_attr_type tl' s)) l) tl'.
  Proof.
    intros.
    assert (NoDup (List.map fst tl')).
    { apply inclb_correct in H, H0. eapply NoDup_incl_NoDup; eauto. }
    generalize dependent tl'. induction l; simpl; intros.
    - destruct tl'; simpl in *; intuition auto; discriminate.
    - destruct a; simpl in *. remember (s, get_attr_type tl' s) as p.
      rewrite Bool.andb_true_iff in H; destruct H. rewrite inb_true_iff in H.
      assert (forall s, In s (List.map fst tl') -> In (s, get_attr_type tl' s) tl').
      { clear; induction tl'; simpl; intros.
        - auto.
        - destruct a; simpl in *. destruct (String.eqb s0 s) eqn:E.
          + rewrite String.eqb_eq in E; subst.
            unfold get_attr_type, access_record. rewrite eqb_refl; auto.
          + rewrite String.eqb_neq in E. right. apply not_eq_sym in E as E'. rewrite <- eqb_neq in E'.
            unfold get_attr_type, access_record. rewrite E'. apply IHtl'. intuition fail. }
      apply H5, In_Permuted in H. destruct H as [tl Htl].
      eapply Permutation_trans; [| apply Htl].
      subst; apply perm_skip.
      assert (forall (l : list (string * expr)) tl tl' s t,
                 incl (List.map fst l) (List.map fst tl') ->
                 Permutation ((s, t) :: tl) tl' ->
                 ~ In s (List.map fst l) -> NoDup (List.map fst tl') ->
                 List.map (fun '(s, _) => (s, get_attr_type tl' s)) l = List.map (fun '(s, _) => (s, get_attr_type tl s)) l).
      { generalize dependent locals; generalize dependent tenv; clear; intros. induction l; simpl; intros; auto.
        destruct a; simpl in *. f_equal.
        - rewrite <- Permutation_NoDup_In_get_attr_type with (tl := (s,t) :: tl) (tl' := tl'); auto.
          + simpl. destruct (String.eqb s s0) eqn:E.
            * exfalso; apply H1; left; symmetry; apply String.eqb_eq; auto.
            * unfold get_attr_type. simpl. rewrite eqb_sym, E. auto.
          + intuition auto with *.
        - eapply IHl; eauto. apply incl_cons_inv in H. intuition fail. }
      erewrite H; eauto.
      + apply IHl.
        * inversion H1. auto.
        * apply Permutation_sym in Htl. apply inclb_complete. apply inclb_correct in H4. auto.
          apply Permutation_map with (f := fst) in Htl. apply Permutation_incl in Htl. unfold incl; intros.
          apply H4 in H6 as H8. apply Htl in H8. inversion H8; auto. simpl in *; subst. inversion H1; intuition fail.
        * apply inclb_complete. apply inclb_correct in H0.
          apply Permutation_map with (f := fst) in Htl. apply Permutation_sym in Htl. apply (Permutation_NoDup Htl) in H3.
          apply Permutation_sym in Htl. apply Permutation_incl in Htl.
          unfold incl; intros. simpl in *. apply incl_cons_inv in Htl. apply Htl in H6 as H8. apply H0 in H8. inversion H8; auto.
          subst. inversion H3; intuition fail.
        * apply Permutation_map with (f := fst) in Htl; apply Permutation_length in Htl. simpl in Htl.
          rewrite <- Htl in H2. apply le_S_n in H2. auto.
        * apply Permutation_map with (f := fst) in Htl. apply Permutation_sym in Htl. apply (Permutation_NoDup Htl) in H3.
          simpl in *. inversion H3; intuition fail.
      + apply inclb_correct; auto.
      + inversion H1; auto.
  Qed.

  Lemma access_record_sound : forall A l s (a : A), access_record l s = Success a -> In (s, a) l.
  Proof.
    induction l; simpl in *; try discriminate. intros.
    destruct a. destruct_match; auto.
    rewrite String.eqb_eq in E. invert_result. auto.
  Qed.

  Ltac unfold_typechecker :=
    lazymatch goal with
    | H: synthesize_expr _ _ _ = Success _ |- _ => unfold synthesize_expr in H
    | H: analyze_expr _ _ _ _ = Success _ |- _ => unfold analyze_expr in H
    end.

  Ltac unfold_fold_typechecker := repeat unfold_typechecker; fold synthesize_expr in *; fold analyze_expr in *.

  Ltac apply_type_of__type_wf :=
    lazymatch goal with
    | H: type_of _ _ _ ?t |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H: type_of _ _ _ (TList ?t) |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H: type_of _ _ _ (TBag ?t) |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H: type_of _ _ _ (TSet ?t) |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H:  type_of _ _ _ (TOption ?t) |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H:  type_of _ _ _ (TDict _ ?t _) |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H:  type_of _ _ _ (TDict _ _ ?t) |- type_wf ?t =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    | H:  type_of _ _ _ (TRecord ?tl) |- context[?tl] =>
        let H' := fresh "H'" in
        apply type_of__type_wf in H as H'
    end.

  Ltac apply_typechecker_IH :=
    lazymatch goal with
    | IH: (forall _ _ _ _, _ -> _ -> (synthesize_expr _ _ ?e = _ -> _) /\ _),
        H: synthesize_expr _ _ ?e = Success _ |- context[?e] => eapply IH in H; eauto
    | IH: (forall _ _ _ _, _ -> _ -> _ /\ (analyze_expr _ _ _ ?e = _ -> _)),
        H: analyze_expr _ _ _ ?e = Success _ |- context[?e] => eapply IH in H; eauto
    | IH: (forall _ _ _ _, _ -> _ -> (synthesize_expr _ _ ?e = _ -> _) /\ _),
        H: synthesize_expr _ _ ?e = Success (?t, _) |- context[?t] => eapply IH in H; eauto
    | IH: (forall _ _ _ _, _ -> _ -> _ /\ (analyze_expr _ _ _ ?e = _ -> _)),
        H: analyze_expr _ _ ?t ?e = Success _ |- context[?t] => eapply IH in H; eauto
    | IH: (forall _ _ _ _, _ -> _ -> (synthesize_expr _ _ ?e = _ -> _) /\ _),
        H: synthesize_expr _ _ ?e = Success (TList ?t, _) |- context[?t] => eapply IH in H
    end.

    Lemma typechecker_sound : forall e Gstore Genv t e',
        tenv_wf Gstore -> tenv_wf Genv ->
        (synthesize_expr Gstore Genv e = Success (t, e') -> type_of Gstore Genv e t) /\
          (analyze_expr Gstore Genv t e = Success e' -> type_wf t -> type_of Gstore Genv e t).
    Proof.
      induction e using expr_IH; intros.
      - (* EVar *)
        split; intros; unfold_fold_typechecker; repeat destruct_match; invert_result; constructor; easy.
      - (* ELoc *)
        split; intros; unfold_fold_typechecker; repeat destruct_match; invert_result; constructor; easy.
      - (* EAtom *)
        split; intros; unfold_fold_typechecker; repeat destruct_match; constructor;
          invert_result; apply atom_typechecker_sound in E; auto.
      - (* EUnop *)
        split; intros; destruct o; simpl in *;
          unfold_fold_typechecker; repeat destruct_match; try invert_result;
          apply_typechecker_IH; try invert_pair; repeat (econstructor; eauto);
          try apply_type_of__type_wf; auto; invert_type_wf; auto.
      - (* EBinop *)
        split; intros; destruct o; simpl in *;
          unfold_fold_typechecker; repeat destruct_match; try invert_result;
          repeat (apply_typechecker_IH; try invert_pair; try econstructor; eauto; try constructor;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto).
      - (* ETernop *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (apply_typechecker_IH; try invert_result; try econstructor; eauto;
                try apply_type_of__type_wf; auto; try invert_type_wf; auto).
        all: constructor.
      - (* EIf *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (apply_typechecker_IH; try invert_result; try econstructor; eauto;
                try apply_type_of__type_wf; auto; try invert_type_wf; auto).
      - (* ELet *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try econstructor; eauto;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto;
                  try apply tenv_wf_step; auto).
      - (* EFlatmap *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try econstructor; eauto;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto;
                  try apply tenv_wf_step; auto).
      - (* EFold *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try econstructor; eauto;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto;
                  try apply tenv_wf_step; auto).
      - (* EACFold *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try econstructor; eauto;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto;
                  try apply tenv_wf_step; auto).
      - (* EACIFold *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try econstructor; eauto;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto;
                  try apply tenv_wf_step; auto).
      - (* ERecord *)
        split; intros; unfold_fold_typechecker; repeat destruct_match.
        + unfold record_type_from in *. repeat destruct_match. invert_result.
          eapply record_type_from'_sound with (Gstore := Gstore) (Genv := Genv) in H; eauto.
          apply TyERecord with (tl := l0); intuition auto.
          * apply Permuted_record_sort.
          * rewrite <- H2; auto.
          * apply StronglySorted_record_sort.
        + unfold record_from in *. destruct_match. invert_result.
          rewrite Bool.andb_true_iff in E1. intuition idtac.
          eapply record_from'_sound with (Gstore := Gstore) in H; eauto; [| apply inclb_correct; auto].
          apply TyERecord with (tl := List.map (fun '(s, e) => (s, get_attr_type l0 s)) l); intuition idtac.
          * apply double_incl_NoDup_Permuted; intuition idtac.
            apply leb_complete. repeat rewrite length_map. auto.
          * rewrite fst_map_fst; auto.
          * inversion H3; auto.
      - (* EAccess *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (apply_typechecker_IH; try invert_result; try econstructor; eauto;
                  try apply_type_of__type_wf; auto; try invert_type_wf; auto).
      - (* EOptmatch *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try apply_type_of__type_wf; auto;
                  try apply tenv_wf_step; try invert_type_wf; auto;
                  try invert_type_wf; auto; try econstructor; eauto).
      - (* ESort *)
        split; intros; unfold_fold_typechecker; repeat destruct_match;
          repeat (try apply_typechecker_IH; try invert_result; try apply_type_of__type_wf; auto;
                  try apply tenv_wf_step; try invert_type_wf; auto;
                  try invert_type_wf; auto; try econstructor; eauto).
    Qed.

    Lemma synthesize_atom_out : forall a t a', synthesize_atom a = Success (t, a') -> a' = a.
    Proof.
      intros a t a' H. destruct a; cbn in H;
        repeat (lazymatch type of H with context[match ?x with _ => _ end] => destruct x end);
        congruence.
    Qed.

    Lemma atom_typechecker_out : forall a t a',
        (synthesize_atom a = Success (t, a') -> type_of_atom a' t) /\
          (analyze_atom t a = Success a' -> type_wf t -> type_of_atom a' t).
    Proof.
      intros a t a'. pose proof (atom_typechecker_sound a t a') as [ H_s H_a ]. split.
      1: intro H; rewrite (synthesize_atom_out _ _ _ H); auto.
      intros H H_wf. pose proof (H_a H H_wf) as H_ty.
      destruct a; cbn in H; unfold compare_types in H;
        repeat (lazymatch type of H with context[match ?x with _ => _ end] => destruct x eqn:? end);
        try congruence; injection H as <-; try assumption.
      all: inversion H_wf; subst.
      all: repeat match goal with H : dict_kind_beq _ _ = true |- _ => apply dict_kind_beq_eq in H; subst end.
      all: constructor; assumption.
    Qed.


    Lemma record_type_from'_out : forall l tl el (Gstore Genv : tenv),
        Forall
          (fun p : string * expr =>
             forall (Gstore0 Genv0 : tenv) (t : type) (e' : expr),
               tenv_wf Gstore0 ->
               tenv_wf Genv0 ->
               (synthesize_expr Gstore0 Genv0 (snd p) = Success (t, e') -> type_of Gstore0 Genv0 e' t) /\
                 (analyze_expr Gstore0 Genv0 t (snd p) = Success e' -> type_wf t -> type_of Gstore0 Genv0 e' t)) l ->
        tenv_wf Gstore ->
        tenv_wf Genv ->
        record_type_from' (map (fun '(s, e') => (s, synthesize_expr Gstore Genv e')) l) = Success (tl, el) ->
        map fst l = map fst tl /\ map fst el = map fst tl /\
          Forall2 (type_of Gstore Genv) (map snd el) (map snd tl) /\ NoDup (map fst tl).
    Proof.
      induction l as [ | [ s e ] l IHl ]; intros tl el Gstore Genv H H_Gs H_Ge H_rec.
      - cbn in H_rec. injection H_rec as <- <-. cbn. intuition auto. apply NoDup_nil.
      - cbn in H_rec.
        destruct (synthesize_expr Gstore Genv e) as [ [ t e' ] | ] eqn:E_e; [ | discriminate ].
        destruct (record_type_from' _) as [ [ tl0 el0 ] | ] eqn:E_l; [ | discriminate ].
        destruct (inb _ _ _) eqn:E_in; [ discriminate | ].
        injection H_rec as <- <-.
        inversion H as [ | ? ? H_hd H_tl ]; subst.
        destruct (IHl tl0 el0 Gstore Genv H_tl H_Gs H_Ge E_l) as (IH1 & IH2 & IH3 & IH4).
        cbn. split; [ f_equal; exact IH1 | split; [ f_equal; exact IH2 | split ] ].
        + constructor; [ | exact IH3 ]. exact (proj1 (H_hd Gstore Genv t e' H_Gs H_Ge) E_e).
        + constructor; [ | exact IH4 ].
          erewrite fst_map_fst in E_in. apply inb_false_iff in E_in. rewrite <- IH1. exact E_in.
    Qed.

    Lemma record_from'_out :
      forall l tl' el Gstore Genv,
        Forall
          (fun p : string * expr =>
             forall (Gstore Genv : tenv) (t : type) (e' : expr),
               tenv_wf Gstore ->
               tenv_wf Genv ->
               (synthesize_expr Gstore Genv (snd p) = Success (t, e') -> type_of Gstore Genv e' t) /\
                 (analyze_expr Gstore Genv t (snd p) = Success e' -> type_wf t -> type_of Gstore Genv e' t)) l ->
        tenv_wf Gstore ->
        tenv_wf Genv ->
        type_wf (TRecord tl') ->
        incl (List.map fst l) (List.map fst tl') ->
        record_from' (List.map (fun '(s, e) => (s, analyze_expr Gstore Genv (get_attr_type tl' s) e)) l) = Success el ->
        let tl := List.map (fun '(s, _) => (s, get_attr_type tl' s)) l in
        List.map fst el = List.map fst tl /\ Forall2 (type_of Gstore Genv) (List.map snd el) (List.map snd tl) /\ NoDup (List.map fst l).
    Proof.
      induction l as [ | [ s e ] l IHl ]; intros tl' el Gstore Genv H H_Gs H_Ge H_wf H_incl H_rec.
      - cbn in H_rec. injection H_rec as <-. cbn. intuition auto. apply NoDup_nil.
      - cbn in H_rec.
        destruct (analyze_expr Gstore Genv (get_attr_type tl' s) e) as [ e' | ] eqn:E_e; [ | discriminate ].
        destruct (record_from' _) as [ el0 | ] eqn:E_l; [ | discriminate ].
        destruct (inb _ _ _) eqn:E_in; [ discriminate | ].
        injection H_rec as <-.
        inversion H as [ | ? ? H_hd H_tl ]; subst.
        assert (H_incl' : incl (List.map fst l) (List.map fst tl'))
          by (intros ? ?; apply H_incl; right; assumption).
        destruct (IHl tl' el0 Gstore Genv H_tl H_Gs H_Ge H_wf H_incl' E_l) as (IH1 & IH2 & IH3).
        cbn. split; [ f_equal; exact IH1 | split ].
        + constructor; [ | exact IH2 ].
          apply (proj2 (H_hd Gstore Genv _ e' H_Gs H_Ge) E_e).
          assert (H_s : In s (List.map fst tl')) by (apply H_incl; left; reflexivity).
          apply In_fst in H_s as [ [ s' t' ] [ H_in E_s ] ]; cbn in E_s; subst s'.
          inversion H_wf; subst.
          lazymatch goal with
          | H_nd : NoDup (List.map fst tl'), H_all : Forall type_wf (List.map snd tl') |- _ =>
              rewrite (NoDup_In_get_attr_type tl' H_nd s t' H_in);
              apply (proj1 (Forall_forall _ _) H_all); exact (in_map snd _ _ H_in)
          end.
        + constructor; [ | exact IH3 ].
          rewrite fst_map_fst in E_in. apply inb_false_iff in E_in. exact E_in.
    Qed.


    Ltac saturate_wf :=
      repeat match goal with
        | H : type_of ?G1 ?G2 _ ?t |- _ =>
            lazymatch goal with
            | _ : type_wf t |- _ => fail
            | _ => assert (type_wf t)
                by (eapply type_of__type_wf; [ | | exact H ];
                    repeat apply tenv_wf_step; assumption)
            end
        | H : type_wf (TList ?t) |- _ =>
            lazymatch goal with _ : type_wf t |- _ => fail | _ => inversion H; subst end
        | H : type_wf (TBag ?t) |- _ =>
            lazymatch goal with _ : type_wf t |- _ => fail | _ => inversion H; subst end
        | H : type_wf (TSet ?t) |- _ =>
            lazymatch goal with _ : type_wf t |- _ => fail | _ => inversion H; subst end
        | H : type_wf (TOption ?t) |- _ =>
            lazymatch goal with _ : type_wf t |- _ => fail | _ => inversion H; subst end
        | H : type_wf (TDict _ ?kt ?vt) |- _ =>
            lazymatch goal with _ : type_wf kt, _ : type_wf vt |- _ => fail | _ => inversion H; subst end
        end.

    Ltac solve_wf := solve [ repeat first [ assumption | apply tenv_wf_step | constructor ] ].

    Ltac tc_out_IH :=
      match goal with
      | IH: (forall _ _ _ _, _ -> _ -> (synthesize_expr _ _ ?e = _ -> _) /\ _),
          H: synthesize_expr ?G1 ?G2 ?e = Success (?t, ?e') |- _ =>
          let H' := fresh "H_ty" in
          assert (H' : type_of G1 G2 e' t)
            by (apply (proj1 (IH G1 G2 t e' ltac:(solve_wf) ltac:(solve_wf)) H));
          clear H
      | IH: (forall _ _ _ _, _ -> _ -> _ /\ (analyze_expr _ _ _ ?e = _ -> _)),
          H: analyze_expr ?G1 ?G2 ?t ?e = Success ?e' |- _ =>
          let H' := fresh "H_ty" in
          assert (H' : type_of G1 G2 e' t)
            by (apply (proj2 (IH G1 G2 t e' ltac:(solve_wf) ltac:(solve_wf)) H); solve_wf);
          clear H
      end.

    Ltac tc_out := repeat (saturate_wf; tc_out_IH); saturate_wf.

    Lemma typechecker_out_sound : forall e Gstore Genv t e',
        tenv_wf Gstore -> tenv_wf Genv ->
        (synthesize_expr Gstore Genv e = Success (t, e') -> type_of Gstore Genv e' t) /\
          (analyze_expr Gstore Genv t e = Success e' -> type_wf t -> type_of Gstore Genv e' t).
    Proof.
      induction e using expr_IH; intros.
      1,2: split; intros; unfold_fold_typechecker; repeat destruct_match; invert_result; constructor; easy.
      1: split; intros; unfold_fold_typechecker; repeat destruct_match; invert_result; constructor;
          apply atom_typechecker_out in E; auto.
      all: try (split; intros; try destruct o; try destruct tag; try destruct ag; cbn in *;
                unfold_fold_typechecker; repeat destruct_match; repeat invert_pair; repeat invert_result;
                tc_out; solve [ repeat (econstructor; eauto) ]).
      split; intros; unfold_fold_typechecker; repeat destruct_match.
      + unfold record_type_from in *. repeat destruct_match. invert_result.
        eapply record_type_from'_out with (Gstore := Gstore) (Genv := Genv) in H; eauto.
        apply TyERecord with (tl := l0); intuition auto.
        * apply Permuted_record_sort.
        * apply StronglySorted_record_sort.
      + unfold record_from in *. destruct_match. invert_result.
        rewrite Bool.andb_true_iff in E1. intuition idtac.
        eapply record_from'_out with (Gstore := Gstore) in H; eauto; [| apply inclb_correct; auto].
        apply TyERecord with (tl := List.map (fun '(s, e) => (s, get_attr_type l0 s)) l); intuition idtac.
        * apply double_incl_NoDup_Permuted; intuition idtac.
          apply leb_complete. repeat rewrite length_map. auto.
        * rewrite fst_map_fst; auto.
        * inversion H3; auto.
    Qed.

    Ltac apply_type_sound_IH :=
      lazymatch goal with
      | H : (tenv_wf ?Genv ->
             forall store env, locals_wf ?Gstore store ->
                               locals_wf ?Genv env -> _),
          H0: tenv_wf ?Genv,
          H1: locals_wf ?Gstore _,
            H2: locals_wf ?Genv _ |- _ =>
          let H' := fresh "H'" in
          pose proof (H H0 _ _ H1 H2) as H'; clear H; inversion H'; subst
      | H : (tenv_wf ?Genv0 ->
             forall _ _, _ -> _ -> type_of_value (interp_expr _ _ ?e) ?t) |- type_of_value (interp_expr _ _ ?e) ?t =>
          apply H; try apply tenv_wf_step; try apply locals_wf_step
      end.

    Lemma fold_right_ext : forall A B (f g : B -> A -> A) a l,
        (forall b a', f b a' = g b a') -> fold_right f a l = fold_right g a l.
    Proof.
      induction l; cbn; intros; auto.
      rewrite IHl; auto.
    Qed.

    Lemma map_filter_ext_pointwise : forall A B (f g : A -> B) (p q : A -> bool) l,
        (forall a, f a = g a) -> (forall a, p a = q a) ->
        map f (filter p l) = map g (filter q l).
    Proof.
      intros. rewrite (filter_ext p q); auto.
      apply map_ext; auto.
    Qed.

    Lemma atom_typechecker_preserve_sem : forall a t a',
        (synthesize_atom a = Success (t, a') -> interp_atom a' = interp_atom a) /\
          (analyze_atom t a = Success a' -> interp_atom a' = interp_atom a).
    Proof.
      destruct a; split; cbn; unfold compare_types; intro H.
      all: repeat (destruct_match_hyp; try discriminate).
      all: inversion H; subst; reflexivity.
    Qed.

    Lemma record_type_from'_preserve_sem : forall (store env : locals) l (Gstore Genv : tenv) tl el,
        Forall
          (fun p : string * expr =>
             forall (Gstore Genv : tenv) (store env : locals) (t : type) (e' : expr),
               (synthesize_expr Gstore Genv (snd p) = Success (t, e') ->
                interp_expr store env e' = interp_expr store env (snd p)) /\
                 (analyze_expr Gstore Genv t (snd p) = Success e' ->
                  interp_expr store env e' = interp_expr store env (snd p))) l ->
        record_type_from' (map (fun '(s, e') => (s, synthesize_expr Gstore Genv e')) l) = Success (tl, el) ->
        map (fun '(s, e) => (s, interp_expr store env e)) el =
          map (fun '(s, e) => (s, interp_expr store env e)) l.
    Proof.
      induction l as [ | [s e] l IHl ]; cbn; intros Gstore Genv tl el H_IH H.
      - invert_result. reflexivity.
      - repeat destruct_match. invert_result.
        inversion H_IH as [ | ? ? H_e H_l ]; subst. cbn [snd] in H_e. cbn.
        f_equal.
        + f_equal. eapply (proj1 (H_e _ _ _ _ _ _)); eassumption.
        + eapply IHl; eassumption.
    Qed.

    Lemma record_from'_preserve_sem : forall (store env : locals) l (Gstore Genv : tenv) tl el,
        Forall
          (fun p : string * expr =>
             forall (Gstore Genv : tenv) (store env : locals) (t : type) (e' : expr),
               (synthesize_expr Gstore Genv (snd p) = Success (t, e') ->
                interp_expr store env e' = interp_expr store env (snd p)) /\
                 (analyze_expr Gstore Genv t (snd p) = Success e' ->
                  interp_expr store env e' = interp_expr store env (snd p))) l ->
        record_from' (map (fun '(s, e) => (s, analyze_expr Gstore Genv (get_attr_type tl s) e)) l) = Success el ->
        map (fun '(s, e) => (s, interp_expr store env e)) el =
          map (fun '(s, e) => (s, interp_expr store env e)) l.
    Proof.
      induction l as [ | [s e] l IHl ]; cbn; intros Gstore Genv tl el H_IH H.
      - invert_result. reflexivity.
      - repeat destruct_match. invert_result.
        inversion H_IH as [ | ? ? H_e H_l ]; subst. cbn [snd] in H_e. cbn.
        f_equal.
        + f_equal. eapply (proj2 (H_e _ _ _ _ _ _)); eassumption.
        + eapply IHl; eassumption.
    Qed.

    Ltac rewrite_preserve_sem_IH :=
      match goal with
      | IH: forall _ _ _ _ _ _, (synthesize_expr _ _ ?e = _ -> _) /\ _,
          H: synthesize_expr _ _ ?e = Success (_, ?e') |- _ =>
          erewrite (proj1 (IH _ _ _ _ _ _) H)
      | IH: forall _ _ _ _ _ _, _ /\ (analyze_expr _ _ _ ?e = _ -> _),
          H: analyze_expr _ _ _ ?e = Success ?e' |- _ =>
          erewrite (proj2 (IH _ _ _ _ _ _) H)
      end.

    Ltac preserve_sem_step :=
      first [ rewrite_preserve_sem_IH
            | reflexivity
            | eapply (proj1 (atom_typechecker_preserve_sem _ _ _)); eassumption
            | eapply (proj2 (atom_typechecker_preserve_sem _ _ _)); eassumption
            | eapply record_type_from'_preserve_sem; eassumption
            | eapply record_from'_preserve_sem; eassumption
            | apply flat_map_ext; intro
            | apply map_filter_ext_pointwise; intro
            | apply map_ext; intro
            | apply filter_ext; intro
            | apply fold_right_ext; intros
            | lazymatch goal with
              | |- VList _ = VList _ => f_equal
              | |- VBag _ = VBag _ => f_equal
              | |- VSet _ = VSet _ => f_equal
              | |- list_to_bag _ = list_to_bag _ => f_equal
              | |- list_to_set _ = list_to_set _ => f_equal
              | |- VRecord _ = VRecord _ => f_equal
              | |- record_sort _ = record_sort _ => f_equal
              end
            | progress cbv beta zeta
            | case_match ].

    Lemma typechecker_preserve_sem : forall e Gstore Genv (store env : locals) t e',
        (synthesize_expr Gstore Genv e = Success (t, e') -> interp_expr store env e' = interp_expr store env e) /\
          (analyze_expr Gstore Genv t e = Success e' -> interp_expr store env e' = interp_expr store env e).
    Proof.
      induction e using expr_IH; intros; split; intro H_tc.
      all: try destruct o; try destruct tag; try destruct ag.
      all: cbn [synthesize_expr analyze_expr] in H_tc; unfold record_type_from, record_from in H_tc;
        repeat destruct_match; try invert_pair; try invert_result; cbn [interp_expr].
      all: repeat preserve_sem_step.
    Qed.

    Ltac type_injection :=
      lazymatch goal with
      | H : TList _ = TList _ |- _ => injection H as H; subst
      | H : TBag _ = TBag _ |- _ => injection H as H; subst
      | H : TSet _ = TSet _ |- _ => injection H as H; subst
      end.

    Ltac apply_locals_wf :=
      match goal with
      | H : locals_wf ?G ?E, H' : map.get ?G ?x = _ |- _ =>
          apply H in H'; unfold get_local; destruct (map.get E x); intuition idtac
      end.
    Ltac invert_Forall :=
      match goal with
      | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
      end.

    Ltac destruct_exists :=
      match goal with
      | H: exists x, _ |- _ => destruct H as [x H]
      end.


    Lemma Forall2_In_Permuted : forall A B (R : A -> B -> Prop) l1 l2 a, Forall2 R l1 l2 -> In a l1 -> exists l1_0 b l2_0, Permutation l1 (a :: l1_0) /\ Permutation l2 (b :: l2_0) /\ R a b /\ Forall2 R l1_0 l2_0.
    Proof.
      intros A B R l1 l2 a HR. induction HR; intros.
      - apply in_nil in H; intuition idtac.
      - inversion H0.
        + exists l, y, l'; subst. intuition auto.
        + apply IHHR in H1. repeat destruct_exists.
          exists (x :: l1_0), b, (y :: l2_0); intuition auto.
          * apply Permutation_trans with (l' := x :: a :: l1_0); auto using perm_swap.
          * apply Permutation_trans with (l' := y :: b :: l2_0); auto using perm_swap.
    Qed.

    Lemma Forall2_Permuted_StronglySorted : forall A B R (l1 : list (string * A)) (l2 : list (string * B)) l1' l2',
        Forall2 R l1 l2 -> NoDup (List.map fst l1) -> (forall x y, R x y -> fst x = fst y) -> Permutation l1 l1' -> Permutation l2 l2' -> StronglySorted record_entry_leb l1' -> StronglySorted record_entry_leb l2' -> Forall2 R l1' l2'.
    Proof.
      intros A B R l1 l2 l1'; generalize dependent l2; generalize dependent l1; induction l1'; intros l1 l2 l2' HR Hnodup Hfst Hpermu1 Hpermu2 Hsorted1 Hsorted2.
      - apply Permutation_sym, Permutation_nil in Hpermu1; subst. inversion HR; subst.
        apply Permutation_nil in Hpermu2; subst; auto.
      - assert (In a l1). { apply Permutation_in with (l := a :: l1'); auto using Permutation_sym. intuition auto with *. }
        eapply Forall2_In_Permuted in H; eauto. repeat destruct_exists. intuition idtac.
        apply Permutation_sym in H. assert (Permutation (b :: l2_0) l2'). { eapply Permutation_trans; eauto. }
        destruct l2' as [| b' l2'].
        + apply Permutation_sym, Permutation_nil in H2. discriminate.
        + apply Hfst in H1 as H1'. assert (b' = b).
          { inversion Hsorted1; inversion Hsorted2; subst.
            apply Permutation_in with (x := b) in H2; intuition auto with *. inversion H2; auto.
            apply (List.Forall_In H11) in H4 as H4'. unfold record_entry_leb in H4'. (* fst b' <= fst b *)
            apply Permutation_sym, Permutation_in with (x := b') in Hpermu2 as H5; intuition auto with *.
            apply Permutation_map with (f := fst) in Hpermu1.
            assert (List.map fst l1 = List.map fst l2).
            { generalize dependent Hfst; generalize dependent HR. clear. intros HR Hfst.
              induction HR; auto. simpl. apply Hfst in H. congruence. }
            simpl in *. rewrite H8 in Hpermu1.
            assert (forall A B (p : A * B) l, In p l -> In (fst p) (List.map fst l)). {
              clear. intros. induction l; intuition idtac.
              inversion H; subst; simpl; intuition idtac. }
            apply H9 in H5. apply Permutation_in with (x := fst b') in Hpermu1; auto.
            assert (String.leb (fst b) (fst b')).
            { inversion Hpermu1.
              - rewrite H1' in H12. rewrite H12. auto. unfold String.leb. rewrite string_compare_refl; auto.
              - apply In_fst in H12 as [p [H12L H12R]]. apply (List.Forall_In H7) in H12L. unfold record_entry_leb in H12L.
                rewrite H12R, H1' in H12L. assumption. } (* fst b <= fst b' *)
            pose proof (leb_antisym _ _ H4' H12). (* fst b = fst b' *)
            assert (NoDup (List.map fst (b' :: l2'))).
            { rewrite H8 in Hnodup. apply Permutation_map with (f := fst) in Hpermu2. simpl in *.
              apply Permutation_sym, Permutation_NoDup in Hpermu2; auto. }
            inversion H14. apply H9 in H4. rewrite <- H13 in H4. intuition idtac. }
          subst.
          assert (Permutation (a :: l1_0) (a :: l1')). { apply Permutation_sym in H0; eapply Permutation_trans; eauto. }
          apply Permutation_cons_inv in H4, H2.
          constructor; intuition auto; eapply IHl1'; eauto.
          * apply Permutation_map with (f := fst), Permutation_NoDup in H0; auto.
            simpl in *; inversion H0; auto.
          * inversion Hsorted1; auto.
          * inversion Hsorted2; auto.
    Qed.

    Lemma Forall2_split : forall A B (l : list A) (l' : list B) f g, Forall2 (fun p p' => f p p' /\ g p p') l l' -> Forall2 f l l' /\ Forall2 g l l'.
    Proof.
      intros. induction H; intuition auto.
    Qed.

    Lemma Forall2_fst_eq : forall A B (l : list (string * A)) (l' : list (string * B)),
        Forall2 (fun p p' => fst p = fst p') l l' <->
        List.map fst l = List.map fst l'.
    Proof.
      intros. split; intro H.
      - induction H; intuition idtac. simpl; congruence.
      - generalize dependent l'. induction l; destruct l'; try discriminate; intuition auto.
        simpl in *. inversion H. constructor; auto.
    Qed.

    Lemma TyVList_def : forall l t, Forall (fun v => type_of_value v t) l <-> type_of_value (VList l) (TList t).
    Proof.
      split; intros.
      - constructor; auto.
      - inversion H; intuition idtac.
    Qed.

    Lemma TyVDict_def : forall l dk kt vt, type_wf kt -> type_wf vt ->
                                        NoDup (map fst l) ->
                                        StronglySorted (fun p p' : value * value => dict_entry_leb p p') l ->
                                        Forall (fun p => type_of_value (fst p) kt /\ type_of_value (snd p) vt) l <-> type_of_value (VDict l) (TDict dk kt vt).
    Proof.
      split; intros.
      - constructor; auto.
      - inversion H3; intuition idtac.
    Qed.

    Lemma record_proj_sound : forall l, NoDup (List.map fst l) ->
                                        forall tl, Forall2 (fun p tp => fst p = fst tp /\ type_of_value (snd p) (snd tp)) l tl ->
                                                   forall x t, In (x, t) tl ->
                                                               type_of_value (record_proj x l) t.
    Proof.
      intros l Hnodup tl Hvt x t Hin. generalize dependent tl. induction l; intros; simpl in *.
      - inversion Hvt; subst. apply in_nil in Hin. intuition idtac.
      - inversion Hvt; subst. destruct a. inversion Hin; subst.
        + destruct H1. simpl in *. subst. unfold record_proj. simpl. rewrite eqb_refl. auto.
        + simpl in *; inversion Hnodup; subst. assert (String.eqb x s = false).
          { apply in_map with (f := fst) in H; simpl in H. apply Forall2_split in H3 as [HL HR]. apply Forall2_fst_eq in HL.
            rewrite eqb_neq. intro contra; subst. rewrite HL in H4. intuition idtac. }
          unfold record_proj; simpl. rewrite H0. eapply IHl; eauto.
    Qed.

    Lemma dict_insert_preserve_NoDup : forall k k' v l,
        ~ In k (map fst l) ->
        k <> k' ->
        ~ In k (map fst (dict_insert k' v l)).
    Proof.
      induction l; intros.
      - simpl; intuition auto.
      - simpl in H. apply Decidable.not_or in H as [HL HR].
        pose proof IHl HR H0; auto.
        simpl. destruct a. unfold value_ltb, value_eqb.
        destruct (value_compare k' v0); simpl; intuition auto.
    Qed.

    Lemma dict_insert_incl : forall k v l, incl (dict_insert k v l) ((k, v) :: l).
    Proof.
      induction l; simpl; intuition auto with *.
      unfold value_ltb, value_eqb; destruct value_compare eqn:E; intuition auto with *.
      apply incl_cons; intuition auto with *.
      unfold incl in *; intros. apply IHl in H.
      inversion H; intuition auto with *. constructor; congruence.
    Qed.

    Ltac destruct_value_compare :=
      lazymatch goal with
      | H: context[value_compare ?x ?y] |- _ =>
          let E := fresh "E" in
          destruct (value_compare x y) eqn: E
      | |- context[value_compare ?x ?y] =>
          let E := fresh "E" in
          destruct (value_compare x y) eqn: E
      end.

    Ltac invert_SSorted :=
      lazymatch goal with
      | H: StronglySorted _ (_ :: _) |- _ => inversion H; subst
      end.

    Ltac invert_NoDup :=
      lazymatch goal with
      | H: NoDup (_ :: _) |- _ => inversion H; subst
      end.

    Ltac invert_In :=
      lazymatch goal with H: In _ (_ :: _) |- _ => inversion H end.

    Lemma dict_insert_sound : forall l dk kt vt k v,
        type_wf kt -> type_wf vt ->
        type_of_value (VDict l) (TDict dk kt vt) ->
        type_of_value k kt ->
        type_of_value v vt ->
        type_of_value (VDict (dict_insert k v l)) (TDict dk kt vt).
    Proof.
      intros. induction l; constructor; simpl; auto.
      1-2: constructor; intuition auto.
      1: apply NoDup_nil. 1: apply SSorted_nil.
      1-3: destruct a as [k' v']; inversion H1; subst;
      assert (Hl: type_of_value (VDict l) (TDict dk kt vt));
      [ lazymatch goal with
         | H1: Forall _ _, H2: NoDup _, H3: StronglySorted _ _ |- _ =>
             inversion H1; inversion H2; inversion H3
         end; constructor; auto | ];
      apply IHl in Hl.
      - unfold value_ltb, value_eqb; destruct_value_compare.
        + invert_Forall; constructor; auto.
        + constructor; auto.
        + invert_Forall; constructor; auto. inversion Hl; auto.
      - unfold value_ltb, value_eqb; destruct_value_compare; simpl in *.
        + apply value_compare_Eq_eq in E. subst; auto.
        + constructor; auto. intro contra. invert_SSorted.
          inversion contra.
          * symmetry in H4. apply eq_value_compare_Eq in H4. congruence.
          * lazymatch goal with
              H: Forall _ l |- _ =>
                rewrite Forall_forall in H;
                apply In_fst in H4 as [[k'' v''] [HL HR]];
                apply H in HL
            end.
            unfold dict_entry_leb in HL; simpl in *; subst.
            unfold value_leb in HL. unfold leb_from_compare in HL. rewrite value_compare_antisym in E.
            simpl in E. destruct_value_compare; discriminate.
        + inversion Hl; subst.
          constructor; auto. invert_NoDup.
          apply dict_insert_preserve_NoDup; auto. intro contra.
          symmetry in contra; apply eq_value_compare_Eq in contra; congruence.
      - unfold value_ltb, value_eqb; destruct_value_compare; simpl in *.
        + apply value_compare_Eq_eq in E; subst; auto.
          invert_SSorted; constructor; auto.
        + constructor; auto. rewrite Forall_forall; intros. destruct x; simpl.
          unfold dict_entry_leb, value_leb, leb_from_compare. simpl. invert_In.
          * invert_pair; subst. rewrite E; auto.
          * invert_SSorted; subst. eapply List.Forall_In in H5; eauto.
            unfold dict_entry_leb, value_leb, leb_from_compare in *. simpl in *.
            destruct_value_compare.
            1:{ apply value_compare_Eq_eq in E0; subst. rewrite E; trivial. }
            1: erewrite value_compare_trans; eauto.
            1: intuition auto with *.
        + inversion Hl; subst. constructor; auto.
          rewrite Forall_forall. intros. apply dict_insert_incl in H4.
          unfold dict_entry_leb, value_leb, leb_from_compare; simpl.
          invert_In; subst; simpl.
          * rewrite value_compare_antisym. rewrite E; auto.
          * invert_SSorted; subst. eapply List.Forall_In in H15; eauto.
    Qed.

    Lemma dict_delete_preserve_NoDup : forall k k' l,
        ~ In k (map fst l) -> ~ In k (map fst (dict_delete k' l)).
    Proof.
      induction l; simpl; auto; intros.
      repeat lazymatch goal with |- context[match ?x with _ => _ end] => destruct x end;
        simpl; intuition idtac.
    Qed.

    Lemma dict_delete_incl : forall k l, incl (dict_delete k l) l.
    Proof.
      induction l; simpl; intuition auto with *.
      lazymatch goal with |- context[match ?x with _ => _ end] => destruct x end;
      intuition auto with *.
    Qed.

    Lemma dict_delete_sound : forall l dk kt vt k,
        type_wf kt -> type_wf vt ->
        type_of_value (VDict l) (TDict dk kt vt) ->
        type_of_value k kt ->
        type_of_value (VDict (dict_delete k l)) (TDict dk kt vt).
    Proof.
      intros; induction l; constructor; simpl; auto using NoDup_nil, SSorted_nil.
      all: destruct a as [k' v']; inversion H1; subst;
        assert (Hl: type_of_value (VDict l) (TDict dk kt vt));
        [ lazymatch goal with
          | H1: Forall _ _, H2: NoDup _, H3: StronglySorted _ _ |- _ =>
              inversion H1; inversion H2; inversion H3
          end; constructor; auto | ];
        apply IHl in Hl; simpl in *.
      - destruct (value_eqb k k').
        + invert_Forall; auto.
        + inversion Hl; subst. invert_Forall. constructor; auto.
      - destruct (value_eqb k k').
        + invert_NoDup; auto.
        + inversion Hl; subst. simpl. constructor; auto.
          apply dict_delete_preserve_NoDup; invert_NoDup; auto.
      - destruct (value_eqb k k').
        + invert_SSorted; auto.
        + inversion Hl; subst. constructor; auto.
          rewrite Forall_forall; intros.
          invert_SSorted. eapply List.Forall_In in H13; eauto.
          apply dict_delete_incl in H3; auto.
    Qed.

    Lemma dict_lookup_sound : forall l dk kt vt k,
        type_wf kt -> type_wf vt ->
        type_of_value (VDict l) (TDict dk kt vt) ->
        type_of_value k kt ->
        type_of_value (VOption (dict_lookup k l)) (TOption vt).
    Proof.
      intros; induction l.
      - constructor.
      - simpl. destruct a as [k' v']. destruct (value_eqb k k');
          match goal with
          | H: type_of_value (VDict (_ :: _)) _ |- _ => inversion H; subst
          end; invert_Forall; auto.
        + constructor. intuition idtac.
        + apply IHl. constructor; auto;
            simpl in *; invert_NoDup; invert_SSorted; auto.
    Qed.

    Lemma Forall_Forall_filter : forall A P (l : list A), Forall P l -> forall f, Forall P (filter f l).
    Proof.
      induction l; simpl; intros.
      - constructor.
      - destruct (f a).
        + constructor; inversion H; intuition auto.
        + apply IHl; inversion H; intuition idtac.
    Qed.

    Lemma flat_map_type_sound : forall l t, type_of_value (VList l) (TList t) ->
                                        forall f t', (forall v, type_of_value v t -> type_of_value (VList (f v)) (TList t')) ->
                                                     type_of_value (VList (flat_map f l)) (TList t').
    Proof.
      induction l; simpl; intros; repeat constructor.
      apply Forall_app. inversion H; inversion H3; subst. split.
      - rewrite TyVList_def. apply H0; auto.
      - try rewrite TyVList_def in *. eapply IHl; eauto.
    Qed.

    Lemma map_type_sound : forall l t, type_of_value (VList l) (TList t) ->
                                       forall f t', (forall v, type_of_value v t -> type_of_value (f v) t') ->
                                                    type_of_value (VList (List.map f l)) (TList t').
    Proof.
      induction l; simpl; intros; repeat constructor; inversion H; inversion H3.
      - intuition auto.
      - rewrite TyVList_def. eapply IHl; eauto. constructor. auto.
    Qed.

  Lemma NoDup_dedup_fst : forall A B P_eqb (l : list (A * B)),
      (forall x y, P_eqb x y = true <-> fst x = fst y) -> NoDup (List.map fst (List.dedup P_eqb l)).
  Proof.
    intros. induction l; simpl; auto using NoDup_nil.
    destruct (find (P_eqb a) l) eqn:E; auto.
    simpl; constructor; auto. intro contra.
    pose proof (find_none _ _ E).
    assert (exists x, In x l /\ fst a = fst x).
    { revert H contra. clear. intros; induction l; simpl in *; intuition idtac.
      destruct (find (P_eqb a0) l) eqn:E.
      - apply IHl in contra; firstorder.
      - simpl in *. firstorder. exists a0; intuition auto. }
    destruct H1 as [x [HL HR]]. apply H0 in HL. apply H in HR. congruence.
  Qed.

  Lemma dedup_In : forall A (x : A) f l, In x (List.dedup f l) -> In x l.
  Proof.
    induction l; simpl; auto.
    lazymatch goal with |- context[match ?x with _ => _ end] => destruct x end; intuition idtac.
    inversion H; auto.
  Qed.

  Ltac invert_type_of_agg :=
    lazymatch goal with
    | H: type_of_aggr _ _ _ |- _ => inversion H; subst
    | H: type_of_aci_aggr _ _ _ |- _ => inversion H; subst
    end.

  Lemma type_of_aggr_sound : forall ag t1 t2,
      type_of_aggr ag t1 t2 ->
      match interp_aggr ag with
      | (zr, op) => type_of_value zr t2 /\
                      forall v acc,
                        type_of_value v t1 -> type_of_value acc t2 ->
                        type_of_value (op v acc) t2
      end.
  Proof.
    intros; invert_type_of_agg; cbn in *.
    all: split; [ constructor | ]; intros;
      repeat lazymatch goal with
          H: type_of_value _ TInt |- _ =>
            inversion H; subst; clear H
        end; cbn; constructor.
  Qed.


  Ltac apply_Forall_In :=
    lazymatch goal with
      H: Forall _ ?l, _: In _ ?l |- _ =>
        eapply List.Forall_In in H; eauto end.

  Ltac rewrite_asm :=
    lazymatch goal with
    | H: ?x = _ |- context[?x] => rewrite H
    | H: ?x = _, H': context[?x] |- _ => rewrite H in H'
    end.

  Ltac rewrite_sym_asm :=
    lazymatch goal with
      H: _ = ?x, H': context[?x] |- _ =>
        rewrite <- H in H'
    end.

  Lemma bag_insert_incl : forall (l : list (value * nat)) v p,
      In p (bag_insert v l) -> fst p = v \/ In p l.
  Proof.
    induction l; cbn; intros; intuition auto.
    1: subst; auto.
    repeat destruct_match_hyp;
      inversion H; subst; auto.
    apply IHl in H0; intuition idtac.
  Qed.

  Lemma bag_insert_preserve_SSorted : forall (l : list (value * nat)) v,
      StronglySorted bag_entry_leb l ->
      StronglySorted bag_entry_leb (bag_insert v l).
  Proof.
    induction l; cbn; intros.
    1: constructor; auto.
    case_match. unfold value_ltb, value_eqb.
    case_match.
    1:{ lazymatch goal with
        H: value_compare _ _ = _ |- _ =>
          apply value_compare_Eq_eq in H; subst
      end. invert_SSorted. constructor; auto. }
    1:{ constructor; auto. constructor; invert_SSorted.
        1:{ unfold bag_entry_leb; cbn. unfold value_leb, leb_from_compare.
            rewrite_asm; auto. }
        1:{ rewrite Forall_forall; intros p H_in.
            apply_Forall_In.
            unfold bag_entry_leb in *; cbn in *.
            unfold value_leb, leb_from_compare in *.
            destruct_match_hyp; try discriminate;
            [ lazymatch goal with
                H: value_compare _ _ = _ |- _ =>
                  apply value_compare_Eq_eq in H; subst end;
              rewrite_asm; auto
            | erewrite value_compare_trans; eauto ]. } }
    1:{ invert_SSorted. constructor; auto.
        rewrite Forall_forall; intros p H_in.
        unfold bag_entry_leb; cbn.
        apply bag_insert_incl in H_in. intuition idtac.
        1:{ subst. unfold value_leb, leb_from_compare.
            rewrite value_compare_antisym. rewrite_asm. auto. }
        1: apply_Forall_In. }
  Qed.

  Lemma list_to_bag_SSorted : forall (l : list value),
      StronglySorted bag_entry_leb (list_to_bag l).
  Proof.
    induction l; cbn.
    1: apply SSorted_nil.
    apply bag_insert_preserve_SSorted; auto.
  Qed.

  Lemma bag_insert_preserve_NoDup : forall (l : list (value * nat)) v,
      NoDup (List.map fst l) ->
      StronglySorted bag_entry_leb l ->
      NoDup (List.map fst (bag_insert v l)).
  Proof.
    induction l; cbn; intros.
    1: constructor; auto.
    case_match. unfold value_ltb, value_eqb.
    case_match; cbn in *.
    1:{ lazymatch goal with
        H: value_compare _ _ = _ |- _ =>
          apply value_compare_Eq_eq in H; subst
      end. auto. }
    1:{ constructor; auto. invert_SSorted.
        cbn. intuition idtac.
        1: lazymatch goal with
             H: ?v = _ |- _ =>
               apply eq_value_compare_Eq in H;
               rewrite value_compare_antisym in H;
               revert H
           end; rewrite_asm; discriminate.
        1:{ lazymatch goal with
            H: In _ (List.map fst _) |- _ =>
              apply In_fst in H;
              destruct H; intuition idtac
          end. apply_Forall_In.
            lazymatch goal with
              H: is_true (bag_entry_leb _ _) |- _ =>
                unfold bag_entry_leb, value_leb, leb_from_compare in H;
                rewrite value_compare_antisym in H;
                revert H
            end; cbn in *. subst; rewrite_asm. discriminate. } }
    1:{ invert_NoDup. invert_SSorted. constructor; auto.
        intro contra. apply In_fst in contra; destruct contra. intuition idtac.
        lazymatch goal with
          H: In _ _ |- _ => apply bag_insert_incl in H;
                            cbn in H; destruct H
        end.
        1:{ subst. rewrite value_compare_refl in *. discriminate. }
        1:{ lazymatch goal with
            H: In _ _ |- _ => apply in_map with (f:=fst) in H
          end; subst; intuition idtac. } }
  Qed.

  Lemma list_to_bag_NoDup : forall (l : list value),
      NoDup (List.map fst (list_to_bag l)).
  Proof.
    induction l; cbn.
    1: apply NoDup_nil.
    apply bag_insert_preserve_NoDup;
      auto using list_to_bag_SSorted.
  Qed.

  Lemma bag_insert_preserve_pos : forall (l : list (value * nat)) v,
      Forall (fun p => 0 < snd p) l ->
      Forall (fun p => 0 < snd p) (bag_insert v l).
  Proof.
    induction 1; cbn; auto.
    unfold value_ltb, value_eqb; repeat case_match;
      repeat constructor; auto.
  Qed.

  Lemma list_to_bag_pos : forall (l : list value),
      Forall (fun p => 0 < snd p) (list_to_bag l).
  Proof.
    induction l; cbn; auto.
    auto using bag_insert_preserve_pos.
  Qed.

  Lemma list_to_bag_incl : forall (l : list value),
      incl (List.map fst (list_to_bag l)) l.
  Proof.
    induction l; cbn; auto using incl_nil_l.
    unfold incl; intros v Hv.
    apply In_fst in Hv; destruct Hv; intuition idtac.
    apply bag_insert_incl in H0; intuition idtac.
    1:{ subst. constructor; auto. }
    1:{ apply in_map with (f:=fst) in H; subst.
        right; auto. }
  Qed.

  (* Turning a list into a bag preserves the element type *)
  Lemma list_to_bag_sound : forall (l : list value) t,
      Forall (fun v => type_of_value v t) l ->
      type_of_value (VBag (list_to_bag l)) (TBag t).
  Proof.
    intros * H. constructor;
      auto using list_to_bag_NoDup, list_to_bag_SSorted, list_to_bag_pos.
    rewrite Forall_forall; intros p H_in.
    apply in_map with (f:=fst) in H_in.
    apply list_to_bag_incl in H_in.
    rewrite Forall_forall in H; auto.
  Qed.

  Lemma bag_remove_keys_incl : forall (l : list (value * nat)) v p,
      In p (bag_remove v l) -> exists q, In q l /\ fst q = fst p.
  Proof.
    induction l as [ | [ v' n' ] l IHl ]; cbn; intros v p H.
    1: contradiction.
    unfold value_ltb, value_eqb in H.
    destruct (value_compare v v') eqn:E_cmp.
    (* Eq *)
    - apply value_compare_Eq_eq in E_cmp; subst.
      cbn in H. destruct n' as [ | [ | n'' ] ].
      1,2: exists p; split; [ right; exact H | reflexivity ].
      cbn in H; destruct H as [ H | H ].
      1:{ exists (v', S (S n'')); split.
          1: left; reflexivity.
          1: rewrite <- H; reflexivity. }
      1: exists p; split; [ right; exact H | reflexivity ].
    (* Lt *)
    - cbn in H. exists p; split; [ exact H | reflexivity ].
    (* Gt *)
    - cbn in H. destruct H as [ H | H ].
      1: exists p; split; [ left; exact H | reflexivity ].
      1:{ apply IHl in H; destruct H as [ q [ H_q H_fst ] ].
          exists q; split; [ right; exact H_q | exact H_fst ]. }
  Qed.

  Lemma bag_remove_preserve_SSorted : forall (l : list (value * nat)) v,
      StronglySorted bag_entry_leb l ->
      StronglySorted bag_entry_leb (bag_remove v l).
  Proof.
    induction l as [ | [ v' n' ] l IHl ]; cbn; intros v H.
    1: constructor.
    unfold value_ltb, value_eqb.
    destruct (value_compare v v') eqn:E_cmp; cbn.
    - apply value_compare_Eq_eq in E_cmp; subst.
      destruct n' as [ | [ | n'' ] ]; invert_SSorted; auto.
      constructor; assumption.
    - assumption.
    - invert_SSorted. constructor.
      1: apply IHl; assumption.
      rewrite Forall_forall; intros p H_in.
      apply bag_remove_keys_incl in H_in; destruct H_in as [ q [ H_q H_fst ] ].
      unfold bag_entry_leb; rewrite <- H_fst.
      lazymatch goal with H: Forall _ l |- _ => rewrite Forall_forall in H; apply H in H_q end.
      exact H_q.
  Qed.

  Lemma bag_remove_preserve_NoDup : forall (l : list (value * nat)) v,
      NoDup (List.map fst l) ->
      StronglySorted bag_entry_leb l ->
      NoDup (List.map fst (bag_remove v l)).
  Proof.
    induction l as [ | [ v' n' ] l IHl ]; cbn; intros v H_nd H_ss.
    1: constructor.
    unfold value_ltb, value_eqb.
    destruct (value_compare v v') eqn:E_cmp; cbn.
    - apply value_compare_Eq_eq in E_cmp; subst.
      destruct n' as [ | [ | n'' ] ]; invert_NoDup; cbn; auto.
    - assumption.
    - invert_NoDup. cbn. constructor.
      1:{ intro contra. apply In_fst in contra.
          destruct contra as [ p [ H_in H_fst ] ].
          apply bag_remove_keys_incl in H_in.
          destruct H_in as [ q [ H_q H_q_fst ] ].
          apply in_map with (f:=fst) in H_q.
          rewrite H_q_fst, H_fst in H_q; auto. }
      1: apply IHl; auto; invert_SSorted; assumption.
  Qed.

  Lemma bag_remove_preserve_pos : forall (l : list (value * nat)) v,
      Forall (fun p => Nat.lt 0 (snd p)) l ->
      Forall (fun p => Nat.lt 0 (snd p)) (bag_remove v l).
  Proof.
    induction l as [ | [ v' n' ] l IHl ]; cbn; intros v H.
    1: constructor.
    unfold value_ltb, value_eqb.
    inversion H; subst.
    destruct (value_compare v v') eqn:E_cmp; cbn.
    - destruct n' as [ | [ | n'' ] ].
      1,2: assumption.
      constructor.
      1: apply Nat.lt_0_succ.
      1: assumption.
    - assumption.
    - constructor.
      1: assumption.
      1: apply IHl; assumption.
  Qed.

  Lemma bag_remove_preserve_ty : forall (l : list (value * nat)) v t,
      Forall (fun p => type_of_value (fst p) t) l ->
      Forall (fun p => type_of_value (fst p) t) (bag_remove v l).
  Proof.
    intros * H. rewrite Forall_forall; intros p H_in.
    apply bag_remove_keys_incl in H_in; destruct H_in as [ q [ H_q H_fst ] ].
    rewrite <- H_fst. rewrite Forall_forall in H; auto.
  Qed.

  Lemma bag_remove_sound : forall (l : list (value * nat)) v t,
      type_of_value (VBag l) (TBag t) ->
      type_of_value (VBag (bag_remove v l)) (TBag t).
  Proof.
    intros * H. inversion H; subst.
    constructor;
      auto using bag_remove_preserve_NoDup, bag_remove_preserve_SSorted,
                 bag_remove_preserve_pos, bag_remove_preserve_ty.
  Qed.

  Lemma bag_diff_sound : forall (l1 l2 : list (value * nat)) t,
      type_of_value (VBag l1) (TBag t) ->
      type_of_value (VBag (bag_diff l1 l2)) (TBag t).
  Proof.
    unfold bag_diff; intros * H.
    induction (bag_to_list l2) as [ | v vs IH ]; cbn.
    1: assumption.
    apply bag_remove_sound; assumption.
  Qed.

  Lemma incl_repeat : forall A (x : A) l n,
      In x l -> incl (repeat x n) l.
  Proof.
    induction n; cbn; auto using incl_nil_l.
    intro. apply incl_cons; auto.
  Qed.

  Lemma bag_to_list_incl : forall (l : list (value * nat)),
     incl (bag_to_list l) (List.map fst l).
  Proof.
    induction l; cbn; auto using incl_nil_l.
    apply incl_app.
    1: apply incl_repeat; constructor; auto.
    1: right; auto.
  Qed.

  Lemma set_insert_incl : forall (l : list value) v p,
      In p (set_insert v l) -> p = v \/ In p l.
  Proof.
    induction l; cbn; intros; intuition auto.
    1: subst; auto.
    repeat destruct_match_hyp;
      inversion H; subst; auto.
    apply IHl in H0; intuition idtac.
  Qed.

  Lemma set_insert_preserve_SSorted : forall (l : list value) v,
      StronglySorted value_leb l ->
      StronglySorted value_leb (set_insert v l).
  Proof.
    induction l; cbn; intros.
    1: constructor; auto.
    unfold value_ltb, value_eqb.
    case_match.
    1:{ lazymatch goal with
        H: value_compare _ _ = _ |- _ =>
          apply value_compare_Eq_eq in H; subst
      end. invert_SSorted. constructor; auto. }
    1:{ constructor; auto. constructor; invert_SSorted.
        1:{ unfold bag_entry_leb; cbn. unfold value_leb, leb_from_compare.
            rewrite_asm; auto. }
        1:{ rewrite Forall_forall; intros p H_in.
            apply_Forall_In.
            unfold bag_entry_leb in *; cbn in *.
            unfold value_leb, leb_from_compare in *.
            destruct_match_hyp; try discriminate;
            [ lazymatch goal with
                H: value_compare _ _ = _ |- _ =>
                  apply value_compare_Eq_eq in H; subst end;
              rewrite_asm; auto
            | erewrite value_compare_trans; eauto ]. } }
    1:{ invert_SSorted. constructor; auto.
        rewrite Forall_forall; intros p H_in.
        unfold value_leb; cbn.
        apply set_insert_incl in H_in. intuition idtac.
        1:{ subst. unfold value_leb, leb_from_compare.
            rewrite value_compare_antisym. rewrite_asm. auto. }
        1: apply_Forall_In. }
  Qed.

  Lemma map_fst_dict_insert : forall k v (d : list (value * value)),
      List.map fst (dict_insert k v d) = set_insert k (List.map fst d).
  Proof.
    intros k v d. induction d as [ | [ k' v' ] d IH ]; cbn [dict_insert set_insert List.map fst]; auto.
    destruct (value_ltb k k') eqn:E1; cbn [List.map fst]; auto.
    destruct (value_eqb k k') eqn:E2; cbn [List.map fst].
    - apply value_eqb_eq in E2; subst. reflexivity.
    - rewrite IH. reflexivity.
  Qed.

  Lemma list_to_set_SSorted : forall (l : list value),
      StronglySorted value_leb (list_to_set l).
  Proof.
    induction l; cbn.
    1: apply SSorted_nil.
    apply set_insert_preserve_SSorted; auto.
  Qed.

  Lemma set_insert_preserve_NoDup : forall (l : list value) v,
      NoDup l ->
      StronglySorted value_leb l ->
      NoDup (set_insert v l).
  Proof.
    induction l; cbn; intros.
    1: constructor; auto.
    unfold value_ltb, value_eqb.
    case_match; cbn in *.
    1:{ lazymatch goal with
        H: value_compare _ _ = _ |- _ =>
          apply value_compare_Eq_eq in H; subst
      end. auto. }
    1:{ constructor; auto. invert_SSorted.
        cbn. intuition idtac.
        1: lazymatch goal with
             H: (?v : value) = _ |- _ =>
               apply eq_value_compare_Eq in H;
               rewrite value_compare_antisym in H;
               revert H
           end; rewrite_asm; discriminate.
        1:{ apply_Forall_In.
            lazymatch goal with
              H: is_true (value_leb _ _) |- _ =>
                unfold value_leb, leb_from_compare in H;
                rewrite value_compare_antisym in H;
                revert H
            end; cbn in *. subst; rewrite_asm. discriminate. } }
    1:{ invert_NoDup. invert_SSorted. constructor; auto.
        intro contra. intuition idtac.
        lazymatch goal with
          H: In _ _ |- _ => apply set_insert_incl in H;
                            cbn in H; destruct H
        end; intuition idtac.
        subst. rewrite value_compare_refl in *. discriminate. }
  Qed.

  Lemma list_to_set_NoDup : forall (l : list value),
      NoDup (list_to_set l).
  Proof.
    induction l; cbn.
    1: apply NoDup_nil.
    apply set_insert_preserve_NoDup;
      auto using list_to_set_SSorted.
  Qed.

  Lemma list_to_set_incl : forall (l : list value),
      incl (list_to_set l) l.
  Proof.
    induction l; cbn; auto using incl_nil_l.
    unfold incl; intros v Hv.
    intuition idtac.
    apply set_insert_incl in Hv; intuition idtac.
    1:{ subst. constructor; auto. }
    1:{ right; auto. }
  Qed.

  Lemma In_set_insert : forall p v (l : list value), In p (set_insert v l) <-> p = v \/ In p l.
  Proof.
    intros. split; [ apply set_insert_incl | ].
    induction l as [ | v' l IH ]; cbn [set_insert In]; intros H.
    1: destruct H as [ -> | [] ]; left; reflexivity.
    destruct (value_ltb v v'); [ destruct H as [ -> | H ]; [ left; reflexivity | right; exact H ] | ].
    destruct (value_eqb v v') eqn:E.
    1: apply value_eqb_eq in E; subst v'; destruct H as [ -> | H ]; [ left; reflexivity | exact H ].
    destruct H as [ -> | [ -> | H ] ].
    1: right; apply IH; left; reflexivity.
    1: left; reflexivity.
    1: right; apply IH; right; exact H.
  Qed.

  Lemma In_list_to_set : forall p (l : list value), In p (list_to_set l) <-> In p l.
  Proof.
    induction l as [ | v l IH ]; cbn [list_to_set fold_right In]; [ reflexivity | ].
    fold (list_to_set l). rewrite In_set_insert, IH. split; intros [ -> | H ]; auto.
  Qed.

  Lemma Forall_map_fst : forall A B (l : list (A * B)) P,
      Forall (fun p => P (fst p)) l <-> Forall P (List.map fst l).
  Proof.
    induction l; cbn; split; auto;
      constructor; invert_Forall; auto;
      [ rewrite <- IHl
      | rewrite IHl]; auto.
  Qed.

  Ltac Forall_fst__Forall_bag_to_list :=
    lazymatch goal with
    | H: context[fun p => type_of_value (fst p) ?t] |- _ =>
        erewrite (Forall_map_fst _ _ _ (fun v => type_of_value v t)) in H;
        eapply incl_Forall in H;
        [ | apply bag_to_list_incl ]
    | |- Forall (fun p => type_of_value _ ?t) _ =>
        erewrite (Forall_map_fst _ _ _
                    (fun v => type_of_value v t));
        eapply incl_Forall; eauto using list_to_bag_incl
    end.

  Lemma map_fst_filter_fst : forall A B (l : list (A * B)) P,
      List.map fst (filter (fun v => P (fst v)) l) = filter (fun v => P v) (List.map fst l).
  Proof.
    induction l; cbn; auto; intros.
    case_match; cbn; auto. rewrite IHl. reflexivity.
  Qed.

  Lemma filter_preserve_SSorted : forall A A_leb (l : list A) P,
      StronglySorted A_leb l -> StronglySorted A_leb (filter P l).
  Proof.
    induction l; cbn; auto; intros.
    invert_SSorted. case_match; auto.
    constructor; auto.
    eapply incl_Forall; eauto using incl_filter.
  Qed.

  Ltac clear_expr_value :=
    lazymatch goal with
      H: VList _ = _ |- _ =>
        clear H
    end.

  Ltac invert_type_of_value_clear :=
    lazymatch goal with
    | H: type_of_value (_ _) _ |- _ =>
        inversion H; subst; clear H
    | H: type_of_value _ (_ _) |- _ =>
        inversion H; subst; clear H
    end.

  (* Inserting well-typed elements into a well-typed set gives a well-typed set *)
  Lemma set_union_sound : forall (l1 l2 : list value) t,
      Forall (fun v => type_of_value v t) l1 ->
      type_of_value (VSet l2) (TSet t) ->
      type_of_value (VSet (fold_right set_insert l2 l1)) (TSet t).
  Proof.
    induction 1; cbn; intros H_l2; auto.
    specialize (IHForall H_l2). inversion IHForall; subst.
    constructor; auto using set_insert_preserve_SSorted, set_insert_preserve_NoDup.
    rewrite Forall_forall; intros ? H_in.
    apply set_insert_incl in H_in as [ H_in | H_in ]; subst; auto.
    apply_Forall_In.
  Qed.

  (* Any subset of a well-typed set, taken in order, is a well-typed set *)
  Lemma set_filter_sound : forall (l : list value) t f,
      type_of_value (VSet l) (TSet t) ->
      type_of_value (VSet (filter f l)) (TSet t).
  Proof.
    intros * H. inversion H; subst. constructor.
    - apply NoDup_filter; assumption.
    - apply filter_preserve_SSorted; assumption.
    - rewrite Forall_forall; intros ? H_in.
      apply filter_In in H_in as [ H_in _ ].
      apply_Forall_In.
  Qed.

  Lemma type_of_aci_aggr_sound : forall ag t1 t2,
      type_of_aci_aggr ag t1 t2 ->
      match interp_aci_aggr ag with
      | (zr, op) => type_of_value zr t2 /\
                      forall v acc,
                        type_of_value v t1 -> type_of_value acc t2 ->
                        type_of_value (op v acc) t2
      end.
  Proof.
    intros; invert_type_of_agg; cbn in *.
    (* AGMin, AGMax *)
    1,2: split; [ constructor | ]; intros;
         repeat lazymatch goal with
               H: type_of_value _ _ |- _ =>
                 inversion H; subst; clear H
             end; cbn; repeat constructor.
    (* AGUnion, AGIntersect *)
    all: split; [ constructor | ]; intros * H_v H_acc;
      inversion H_v; subst; inversion H_acc; subst; cbn;
      [ repeat constructor; auto | ].
    all: lazymatch goal with
         | H: type_of_value _ (TSet _) |- _ => inversion H; subst
         end; constructor.
    - apply set_union_sound; auto.
    - apply set_filter_sound; auto.
  Qed.

  (* Restricting a well-typed dictionary to a range of keys keeps it well-typed *)
  Lemma dict_range_sound : forall (d : list (value * value)) dk kt vt lo hi,
      type_of_value (VDict d) (TDict dk kt vt) ->
      type_of_value (VDict (dict_range lo hi d)) (TDict dk kt vt).
  Proof.
    unfold dict_range; intros * H. inversion H; subst. constructor.
    - rewrite Forall_forall in *; intros ? H_in.
      apply filter_In in H_in as [ H_in _ ]. auto.
    - rewrite map_fst_filter_fst with (P := in_key_range lo hi).
      apply NoDup_filter; assumption.
    - apply filter_preserve_SSorted; assumption.
  Qed.

  (* Removing a range of keys from a well-typed dictionary keeps it well-typed. *)
  Lemma dict_range_delete_sound : forall (d : list (value * value)) dk kt vt lo hi,
      type_of_value (VDict d) (TDict dk kt vt) ->
      type_of_value (VDict (dict_range_delete lo hi d)) (TDict dk kt vt).
  Proof.
    unfold dict_range_delete; intros * H. inversion H; subst. constructor.
    - rewrite Forall_forall in *; intros ? H_in.
      apply filter_In in H_in as [ H_in _ ]. auto.
    - rewrite map_fst_filter_fst with (P := fun k => negb (in_key_range lo hi k)).
      apply NoDup_filter; assumption.
    - apply filter_preserve_SSorted; assumption.
  Qed.

  (* The least key of a well-typed dictionary has the key type. *)
  Lemma dict_min_key_sound : forall (d : list (value * value)) kt vt,
      Forall (fun p => type_of_value (fst p) kt /\ type_of_value (snd p) vt) d ->
      type_of_value (VOption (dict_min_key d)) (TOption kt).
  Proof.
    intros * H. destruct d as [ | [ k v ] d ]; cbn.
    - constructor.
    - constructor. inversion H as [ | ? ? Hhd ? ]. apply Hhd.
  Qed.

  Lemma dict_min_key_is_least : forall (d : list (value * value)) k,
      StronglySorted dict_entry_leb d ->
      dict_min_key d = Some k ->
      Forall (fun p => value_leb k (fst p) = true) d.
  Proof.
    intros * Hss Hmin. destruct d as [ | [ k0 v0 ] d ]; cbn in Hmin.
    - discriminate.
    - inversion Hmin; subst. inversion Hss as [ | ? ? ? Hall ]; subst.
      constructor.
      + cbn. unfold value_leb, leb_from_compare. rewrite value_compare_refl. reflexivity.
      + rewrite Forall_forall in *; intros p Hp.
        specialize (Hall p Hp). unfold dict_entry_leb in Hall. cbn in Hall.
        exact Hall.
  Qed.

  Lemma type_sound : forall Gstore Genv e t,
      type_of Gstore Genv e t ->
      tenv_wf Gstore -> tenv_wf Genv ->
      forall store env,
        locals_wf Gstore store -> locals_wf Genv env ->
        type_of_value (interp_expr store env e) t.
    Proof.
      intros Gstore Genv e t H H_Gstore H_Genv. induction H using type_of_IH; simpl; intros store env H_store H_env; auto.
      1, 2: (* TyEVar | TyELoc *)
        apply_locals_wf.
      - (* TyEAtom *)
        match goal with H : type_of_atom _ _ |- _ => inversion H end; subst; constructor;
        auto using SSorted_nil, Forall_nil, NoDup_nil.
      - (* TyEUnop *)
        inversion H; apply_type_sound_IH; try discriminate;
          try solve [ repeat constructor; auto ];
          (* OTrigrams: every window is a string.  Solved here rather than by
             a positional selector below, so the selectors keep their places. *)
          try solve [ constructor; apply Forall_forall; intros ? H_in;
                      apply in_map_iff in H_in as [ ? [ E ? ] ]; subst;
                      constructor ].
        (* ODictValues *)
        1:{ lazymatch goal with H: TDict _ _ _ = TDict _ _ _ |- _ => inversion H; subst end.
            apply list_to_bag_sound.
            rewrite Forall_forall; intros v H_in.
            apply in_map_iff in H_in; destruct H_in as [p [H_eq H_p]]; subst.
            lazymatch goal with
              H: Forall _ ?l, H': In _ ?l |- _ => rewrite Forall_forall in H; apply H in H'
            end; intuition auto. }
        (* OSetOfBag *)
        1:{ lazymatch goal with H: TBag _ = TBag _ |- _ => inversion H; subst end.
            cbn. constructor.
            - assumption.
            - apply StronglySorted_map_fst_bag; assumption.
            - rewrite Forall_map; assumption. }
         1:{ lazymatch goal with H: TList _ = TList _ |- _ => inversion H; subst end.
             cbn. constructor; auto using list_to_bag_NoDup, list_to_bag_SSorted, list_to_bag_pos.
             rewrite Forall_forall; intros ? H_in.
             lazymatch goal with
               H: Forall _ _ |- _ =>
                 eapply incl_Forall in H; [ | apply list_to_bag_incl ]
             end.
             apply in_map with (f:=fst) in H_in.
             apply_Forall_In. }
         1:{ lazymatch goal with H: TList _ = TList _ |- _ => inversion H; subst end.
             cbn. constructor; auto using list_to_set_NoDup, list_to_set_SSorted.
             eapply incl_Forall; [ apply list_to_set_incl | ]; auto. }
         1:{ lazymatch goal with
               H: TDict _ _ _ = TDict _ _ _ |- _ => inversion H; subst
             end.
             eapply dict_min_key_sound; eauto. }
      - (* TyEBinop *)
        inversion H; subst.
        16:{ (* OLookup. *)
          cbn. revert IHtype_of2. apply_type_sound_IH. intros.
          eapply dict_lookup_sound with (dk := Unranged);[ | | | apply IHtype_of2 ]; auto;
          try apply_type_of__type_wf; try invert_type_wf; auto.
          constructor; auto. }
        16:{ (* ODelete *)
          cbn. revert IHtype_of2. apply_type_sound_IH. intros.
          eapply dict_delete_sound;[ | | | apply IHtype_of2 ]; auto;
          try apply_type_of__type_wf; try invert_type_wf; auto.
          constructor; auto. }
        14:{ revert IHtype_of2; apply_type_sound_IH; intros.
             cbn. constructor; auto using bag_insert_preserve_pos,
               bag_insert_preserve_SSorted, bag_insert_preserve_NoDup.
             rewrite Forall_forall; intros ? H_in.
             eapply bag_insert_incl in H_in as [ H_in | H_in ].
             2: apply_Forall_In.
             rewrite_asm; auto. }
        14:{ revert IHtype_of2; apply_type_sound_IH; intros.
             cbn. constructor; auto using set_insert_preserve_SSorted, set_insert_preserve_NoDup.
             rewrite Forall_forall; intros ? H_in.
             eapply set_insert_incl in H_in as [ H_in | H_in ].
             2: apply_Forall_In.
             rewrite_asm; auto. }
        14:{ (* OSetUnion *)
             repeat apply_type_sound_IH. cbn. apply set_union_sound; auto; constructor; auto. }
        14:{ (* OSetIntersect *)
             repeat apply_type_sound_IH. cbn. apply set_filter_sound; constructor; auto. }
        14:{ (* OSetDiff *)
             repeat apply_type_sound_IH. cbn. apply set_filter_sound; constructor; auto. }
        14:{ (* OSetMem *)
             revert IHtype_of2; apply_type_sound_IH; intros.
             cbn. constructor. }
        14:{ (* OStrContains *)
             repeat apply_type_sound_IH. cbn. constructor. }
        (* OBagDiff, then OWords. *)
        14:{ repeat apply_type_sound_IH. cbn. apply bag_diff_sound; constructor; auto. }
        14:{ (* OWords: every element of the result is one of the words *)
             repeat apply_type_sound_IH. cbn. constructor.
             apply Forall_forall; intros v H_in.
             apply in_map_iff in H_in as [ w [ E_w _ ] ]; subst v. constructor. }
        all: repeat apply_type_sound_IH; try discriminate; try type_injection; repeat constructor; auto.
        + apply Forall_app; auto.
        + assert (forall len lo, Forall (fun v => type_of_value v TInt) (eval_range lo len)).
          { clear; induction len; simpl; intros.
            - apply Forall_nil.
            - repeat constructor; auto. }
          auto.
      - (* TyETernop *)
        inversion H; subst.
        + (* OInsert *)
          cbn. revert IHtype_of2; revert IHtype_of3. apply_type_sound_IH; intros.
          apply dict_insert_sound; auto;
            try apply_type_of__type_wf; try invert_type_wf; auto.
          constructor; auto.
        + (* OSubstring *)
          repeat apply_type_sound_IH. cbn. constructor.
        + (* ODictRange *)
          cbn. revert IHtype_of2; revert IHtype_of3. apply_type_sound_IH; intros.
          apply dict_range_sound. constructor; auto.
        + (* ODictRangeDelete *)
          cbn. revert IHtype_of2; revert IHtype_of3. apply_type_sound_IH; intros.
          apply dict_range_delete_sound. constructor; auto.
      - (* TyEIf *)
        repeat apply_type_sound_IH;
          match goal with
          | |- type_of_value (if ?b then _ else _) _ => destruct b; constructor; auto
          end.
      - (* TyELet *)
        repeat apply_type_sound_IH; try constructor;
          try apply_type_of__type_wf; try invert_type_wf; auto.
      - (* TyEFlatmap_List *)
        repeat apply_type_sound_IH;
        clear H1. constructor. induction l; simpl.
        + apply Forall_nil.
        + apply Forall_app; split.
          * invert_Forall.
            assert (type_of_value (interp_expr store (map.put env x a) e2) (TList t2)).
            { apply_type_sound_IH; auto. apply type_of__type_wf in H; try invert_type_wf; auto. }
            inversion H1; auto.
          * apply IHl. inversion H3. assumption.
      - (* TyEFlatmap_Bag *)
        repeat apply_type_sound_IH.
        lazymatch goal with
          H: VBag _ = _ |- _ => clear H end.
        constructor; auto using list_to_bag_NoDup, list_to_bag_SSorted, list_to_bag_pos.
        rewrite Forall_forall. intros ? H_in.
        apply in_map with (f:=fst) in H_in.
        apply list_to_bag_incl in H_in. Forall_fst__Forall_bag_to_list.
        remember (bag_to_list l) as l'. clear Heql'.
        induction l'; cbn in *; intuition idtac.
        rewrite in_app_iff in H_in. invert_Forall; intuition auto.
        eapply IHtype_of2 in H_store as H_e2.
        2:{ apply tenv_wf_step; auto. apply_type_of__type_wf; auto.
            invert_type_wf; auto. }
        2:{ apply locals_wf_step; eauto. }
        inversion H_e2; subst.
        repeat rewrite_sym_asm.
        Forall_fst__Forall_bag_to_list.
        apply_Forall_In.
      - (* TyEFlatmap_Set *)
        repeat apply_type_sound_IH.
        lazymatch goal with
          H: VSet _ = _ |- _ => clear H end.
        constructor; auto using list_to_set_NoDup, list_to_set_SSorted.
        rewrite Forall_forall. intros ? H_in.
        apply list_to_set_incl in H_in.
        apply in_flat_map in H_in. destruct H_in; intuition idtac.
        apply_Forall_In.
        eapply IHtype_of2 in H_store as H_e2.
        2:{ apply tenv_wf_step; auto. apply_type_of__type_wf; auto.
            invert_type_wf; auto. }
        2:{ apply locals_wf_step; eauto. }
        inversion H_e2; subst.
        repeat rewrite_sym_asm.
        apply_Forall_In.
      - (* TyEFold *)
        repeat apply_type_sound_IH;
          try (match goal with
               | H: VList ?l = _ |- _ => clear H
               end; induction l; simpl; try constructor; auto; apply_type_sound_IH; auto;
               match goal with
               | H: Forall _ (_ :: _) |- _ => inversion H; subst
               end);
               repeat apply locals_wf_step; auto; repeat apply tenv_wf_step; auto;
          try apply_type_of__type_wf; try invert_type_wf; auto.
        all: match goal with
             | H: VList ?l = _ |- type_of_value (fold_right _ _ ?l) _ => clear H; induction l end;
          simpl; try constructor; auto; apply_type_sound_IH; auto;
          match goal with
          | H: Forall _ (_ :: _) |- _ => inversion H; subst
          end;
          repeat apply locals_wf_step; auto; repeat apply tenv_wf_step; auto;
          try apply_type_of__type_wf; try invert_type_wf; auto.
      - (* TyEACFold *)
        apply_type_sound_IH.
        lazymatch goal with
          H: type_of_aggr _ _ _ |- _ =>
            apply type_of_aggr_sound in H
        end.
        match goal with
        | H: VBag ?l = _ |- _ => clear H
        end;
        unfold bag_to_list. destruct (interp_aggr ag) as [zr op]; intuition idtac.
        induction l; cbn; auto; intros.
        destruct a; cbn in *. rewrite fold_right_app.
        invert_NoDup; repeat invert_Forall; invert_SSorted.
        destruct n; auto.
        induction n; [ cbn; auto | ].
        assert (E_repeat: forall A (v:A) n, repeat v (S n) = v :: repeat v n).
        { auto. }
        rewrite E_repeat. cbn [fold_right].
        apply H2; auto. apply IHn; cbn; auto.
        1: constructor; auto.
        1: apply Nat.lt_0_succ.
      - (* TyEACIFold *)
        apply_type_sound_IH.
        lazymatch goal with
          H: type_of_aci_aggr _ _ _ |- _ =>
            apply type_of_aci_aggr_sound in H
        end.
        match goal with
        | H: VSet ?l = _ |- _ => clear H
        end.
        destruct (interp_aci_aggr ag) as [zr op]; intuition idtac.
        induction l; cbn; auto; intros.
        invert_NoDup; repeat invert_Forall; invert_SSorted.
        auto.
      - (* TyERecord *)
        constructor; auto.
        + apply Permutation_NoDup with (l := List.map fst tl); auto. apply Permutation_map; auto.
        + remember (fun p tp => fst p = fst tp /\ type_of_value (snd p) (snd tp)) as R.
          assert (Forall2 R (List.map (fun '(s, e0) => (s, interp_expr store env e0)) l) tl).
          { revert H_Genv H_store H_env H H1 HeqR. clear; intros; generalize dependent tl.
            induction l; simpl; intros; destruct tl; try discriminate.
            - intuition auto.
            - destruct a, p; simpl in *; subst. constructor.
              + simpl. split; try congruence. inversion H1; auto.
              + apply IHl; inversion H; inversion H1; intuition idtac. }
          eapply Forall2_Permuted_StronglySorted; eauto.
          * rewrite fst_map_fst; rewrite H; auto.
          * subst; intuition idtac.
          * apply Permuted_record_sort.
          * apply StronglySorted_record_sort.
      - (* TyEAccess *)
        repeat apply_type_sound_IH. eapply record_proj_sound; eauto.
        + rewrite <- H1 in *. assert (E: List.map fst l = List.map fst tl).
          { revert H5; clear; intros H5. induction H5; simpl; auto.
            intuition idtac; congruence. }
          rewrite E; auto.
        + apply access_record_sound; auto.
      - (* TyEOptMatch *)
        repeat apply_type_sound_IH; auto; try constructor;
          try apply_type_of__type_wf; try invert_type_wf; auto.
      - (* TyESort_List *)
        repeat apply_type_sound_IH. constructor. rewrite Forall_forall; intros.
        eapply List.Forall_In in H2; eauto. eapply Permutation_in.
        1: apply Permutation_sym, Permuted_value_sort. auto.
      - (* TyESort_Bag *)
        repeat apply_type_sound_IH. constructor. rewrite Forall_forall; intros.
        Forall_fst__Forall_bag_to_list. apply_Forall_In.
      - (* TyESort_Set *)
        repeat apply_type_sound_IH. constructor. rewrite Forall_forall; intros. apply_Forall_In.
    Qed.

    Lemma type_at_wf : forall p t t',
        type_wf t -> type_at t p = Some t' -> type_wf t'.
    Proof.
      induction p; cbn; intros t t' H_wf H.
      1: congruence.
      destruct t; try discriminate.
      destruct (access_record l a) eqn:E; try discriminate.
      inversion H_wf; subst.
      eapply IHp; [ | eassumption ].
      eapply Forall_access_record; eassumption.
    Qed.

    Lemma typecheck_inv_sound : forall Gstore i u,
        tenv_wf Gstore -> typecheck_inv Gstore i = Success u -> inv_wf Gstore i.
    Proof.
      unfold typecheck_inv; intros * H_Gs H.
      destruct i; try discriminate.
      destruct (map.get Gstore tbl) as [ t | ] eqn:E_t; try discriminate.
      destruct (type_at t path) as [ [] | ] eqn:E_p; try discriminate.
      destruct (analyze_expr _ _ _ _) eqn:E_c; try discriminate.
      assert (H_row : type_wf t0).
      1:{ apply H_Gs in E_t. eapply type_at_wf in E_p; [ | eassumption ].
          inversion E_p; assumption. }
      econstructor; [ eassumption | eassumption | ].
      eapply typechecker_sound; [ | | eassumption | constructor ]; auto.
      apply tenv_wf_step; auto.
      unfold tenv_wf; intros. rewrite map.get_empty in *; discriminate.
    Qed.

    Lemma typecheck_invs_sound : forall Gstore invs u,
        tenv_wf Gstore -> typecheck_invs Gstore invs = Success u ->
        Forall (inv_wf Gstore) invs.
    Proof.
      induction invs; cbn; intros u H_Gs H; auto.
      destruct (typecheck_inv Gstore a) eqn:E; try discriminate.
      constructor; eauto using typecheck_inv_sound.
    Qed.

    Ltac apply_cmd_tc_sound_IH :=
      lazymatch goal with
      | IH: context[well_typed _ _ ?c] |- well_typed _ _ ?c =>
          eapply IH; eauto
      end.

    Lemma command_typechecker_sound : forall Gstore Genv c c',
        tenv_wf Gstore -> tenv_wf Genv ->
        typecheck Gstore Genv c = Success c' -> well_typed Gstore Genv c.
    Proof.
      intros Gstore Genv c; revert Gstore Genv.
      induction c; simpl; intros Gstore Genv c' H_str H_env H.
      all: repeat destruct_match.
      1,2: try constructor; try apply_cmd_tc_sound_IH.
      1,3,6: lazymatch goal with
           | H: synthesize_expr _ _ _ = Success _ |- _ =>
               let H_wf := fresh "H_wf" in
               apply typechecker_sound in H; auto;
               apply type_of__type_wf in H as H_wf; auto
           end.
      1,3: econstructor; [ eassumption | ];
      apply_cmd_tc_sound_IH; apply tenv_wf_step; try invert_type_wf; auto.
      - econstructor; [ eassumption | exact I | | | ].
        1: apply_cmd_tc_sound_IH; apply tenv_wf_step; auto.
        1: eapply typecheck_invs_sound; [ apply tenv_wf_step; auto | eassumption ].
        1: assumption.
      - lazymatch goal with
        | H : type_wf_comp _ = true |- _ => apply type_wf_comp_sound in H
        end.
        lazymatch goal with
        | H : Success (_, _) = Success (_, _) |- _ => injection H as ? ?; subst
        end.
        econstructor; [ eapply typechecker_sound; eauto | exact eq_refl | | | ].
        1: apply_cmd_tc_sound_IH; apply tenv_wf_step; auto.
        1: eapply typecheck_invs_sound; [ apply tenv_wf_step; auto | eassumption ].
        1: assumption.
      - econstructor; eauto. eapply typechecker_sound; eauto.
      - constructor; try apply_cmd_tc_sound_IH.
        eapply typechecker_sound; eauto. constructor.
    Qed.

    Lemma command_typechecker_preserve_sem : forall c Gstore Genv c',
        typecheck Gstore Genv c = Success c' ->
        forall store env : locals, interp_command store env c' = interp_command store env c.
    Proof.
      induction c; cbn [typecheck]; intros Gstore Genv c' H store env.
      all: repeat destruct_match; repeat invert_pair; repeat invert_result; cbn [interp_command].
      all: repeat match goal with
             | H : synthesize_expr ?G ?G' ?e = Success (?t, ?e') |- context[interp_expr ?s ?v ?e'] =>
                 rewrite (proj1 (typechecker_preserve_sem e G G' s v t e') H)
             | H : analyze_expr ?G ?G' ?t ?e = Success ?e' |- context[interp_expr ?s ?v ?e'] =>
                 rewrite (proj2 (typechecker_preserve_sem e G G' s v t e') H)
             end.
      all: repeat match goal with
             | IH : forall _ _ _, typecheck _ _ ?c = Success _ -> _,
                 H : typecheck ?G ?G' ?c = Success ?c' |- context[interp_command ?s ?v ?c'] =>
                 rewrite (IH G G' c' H s v)
             end.
      all: try reflexivity.
      destruct (interp_expr store env e); try reflexivity.
      generalize store as st. induction l as [ | v l IHl ]; cbn; intros st; [ reflexivity | ].
      lazymatch goal with
      | H : typecheck ?G ?G' c = Success ?c' |- _ => rewrite (IHc G G' c' H st (map.put env x v))
      end.
      apply IHl.
    Qed.

    Lemma locals_wf_restored : forall Gstore store store' x t,
        locals_wf Gstore store ->
        locals_wf (map.put Gstore x t) store' ->
        locals_wf Gstore (map.update store' x (map.get store x)).
    Proof.
      unfold locals_wf; intros Gstore store store' x t H_str H_str' x' t' H.
      destruct (String.eqb x x') eqn:E.
      + rewrite eqb_eq in E; subst. rewrite Properties.map.get_update_same.
        apply H_str; auto.
      + rewrite eqb_neq in E. rewrite Properties.map.get_update_diff; try congruence.
        apply H_str'. rewrite map.get_put_diff; congruence.
    Qed.

    Lemma command_type_sound : forall Gstore Genv c,
      well_typed Gstore Genv c ->
      tenv_wf Gstore -> tenv_wf Genv ->
      forall store env,
        locals_wf Gstore store -> locals_wf Genv env ->
        locals_wf Gstore (interp_command store env c).
    Proof.
      intros Gstore Genv c H. induction H; simpl;
        intros H_Gstr H_Genv store env H_str H_env; auto.
      - apply IHwell_typed; auto.
        + apply tenv_wf_step; auto. apply type_of__type_wf in H; auto.
        + apply locals_wf_step; auto. eapply type_sound; eauto.
      - eapply locals_wf_restored; auto. apply IHwell_typed; auto.
        + apply tenv_wf_step; auto. apply type_of__type_wf in H; auto.
        + apply locals_wf_step; auto. eapply type_sound; eauto.
      - unfold locals_wf. intros x0 t' H'.
        destruct (String.eqb x x0) eqn:E;
          [ rewrite eqb_eq in E; subst; rewrite map.get_put_same
          | rewrite eqb_neq in E; rewrite map.get_put_diff; try congruence ].
        + rewrite H' in H; injection H as H; subst.
          eapply type_sound; eauto.
        + apply H_str; auto.
      - repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; auto.
      - match goal with |- context[match ?x with _ => _ end] => destruct x eqn:E end; auto.
        apply type_of__type_wf in H as H_wf; auto.
        eapply type_sound in H; eauto. rewrite E in H. inversion H; subst. clear E H.
        generalize dependent store. induction l; simpl; auto; intros.
        apply IHl; try invert_Forall; intuition idtac. apply H; auto.
        + apply tenv_wf_step; auto. invert_type_wf; auto.
        + apply locals_wf_step; auto.
    Qed.
  End WithMap.
End WithWord.
