Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import List String ZArith Permutation.
Import ListNotations.

(* Relational operations written as flatmaps.
   The variable bound by the flatmap and the variable in the singleton
   are separate parameters so that the notations can be used as patterns;
   a rewrite using a pattern checks that they are equal. *)

(* filter e x p, as written in the source: [x <- e, check(p), ret x] *)
Notation flatmap_filter_list e x p y t1 t2 :=
  (EFlatmap LikeList e x
     (EIf p (EBinop OCons (EVar y) (EAtom (ANil t1))) (EAtom (ANil t2)))).

(* The bag version of flatmap_filter_list *)
Notation flatmap_filter_bag e x p y t1 t2 :=
  (EFlatmap LikeBag e x
     (EIf p (EBinop OBagInsert (EAtom (AEmptyBag t1)) (EVar y)) (EAtom (AEmptyBag t2)))).

(* The set version of flatmap_filter_list *)
Notation flatmap_filter_set e x p y t1 t2 :=
  (EFlatmap LikeSet e x
     (EIf p (EBinop OSetInsert (EAtom (AEmptySet t1)) (EVar y)) (EAtom (AEmptySet t2)))).

(* map e x r on bags, as produced by bag_of from [x <- e, ret r] *)
Notation flatmap_proj_bag e x r t :=
  (EFlatmap LikeBag e x (EBinop OBagInsert (EAtom (AEmptyBag t)) r)).

(* map e x r on sets, as produced by set_of from [x <- e, ret r] *)
Notation flatmap_proj_set e x r t :=
  (EFlatmap LikeSet e x (EBinop OSetInsert (EAtom (AEmptySet t)) r)).

(* The rows of l whose attribute ka equals k replaced by new, which reads the
   row as x *)
Definition update_of (e : expr) : option (expr * string * string * expr * expr) :=
  match e with
  | EFlatmap LikeList l x
      (EBinop OCons (EIf (EBinop OEq (EAccess (EVar x1) ka) k) new (EVar x2)) (EAtom (ANil _))) =>
      if (String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k))%bool
      then Some (l, x, ka, k, new) else None
  | _ => None
  end.

Definition row_key (attr : string) (v : value) : value :=
  match v with
  | VRecord r => record_proj attr r
  | _ => VUnit
  end.

Lemma update_of_spec : forall e l x ka k new,
    update_of e = Some (l, x, ka, k, new) ->
    exists t, e = EFlatmap LikeList l x
                    (EBinop OCons (EIf (EBinop OEq (EAccess (EVar x) ka) k) new (EVar x)) (EAtom (ANil t)))
              /\ free_immut_in x k = false.
Proof.
  unfold update_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <-.
  repeat match goal with
         | H : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ]
         | H : negb _ = true |- _ => apply Bool.negb_true_iff in H
         | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst
         end.
  eauto.
Qed.

Lemma NoDup_map_inj : forall A B (f : A -> B) l x y,
    NoDup (List.map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [ | a l IH ]; cbn [List.map In]; intros * H_nd H_x H_y E; [ contradiction | ].
  inversion H_nd as [ | ? ? H_nin H_nd' ]; subst.
  destruct H_x as [ <- | H_x ], H_y as [ <- | H_y ]; auto.
  1: exfalso; apply H_nin; rewrite E; apply in_map; exact H_y.
  1: exfalso; apply H_nin; rewrite <- E; apply in_map; exact H_x.
Qed.

Lemma filter_all : forall A (g : A -> bool) l, (forall x, In x l -> g x = true) -> filter g l = l.
Proof.
  induction l as [ | a l IH ]; cbn [filter In]; intros H; [ reflexivity | ].
  rewrite H by auto. f_equal. apply IH; auto.
Qed.

Lemma update_no_match : forall ka (K : value) (g : value -> value) rows,
    (forall v, In v rows -> row_key ka v <> K) ->
    List.map (fun v => if value_eqb (row_key ka v) K then g v else v) rows = rows.
Proof.
  induction rows as [ | v rows IH ]; cbn [List.map In]; intros H; [ reflexivity | ].
  rewrite IH by auto. destruct (value_eqb (row_key ka v) K) eqn:E; [ | reflexivity ].
  apply value_eqb_eq in E. exfalso; eapply H; [ left; reflexivity | exact E ].
Qed.

(* Updating the one row with key K is deleting it and inserting the update *)
Lemma update_perm : forall ka (K : value) (g : value -> value) rows r,
    NoDup (List.map (row_key ka) rows) -> In r rows -> row_key ka r = K ->
    Permutation (List.map (fun v => if value_eqb (row_key ka v) K then g v else v) rows)
      (g r :: filter (fun v => negb (value_eqb (row_key ka v) K)) rows).
Proof.
  induction rows as [ | v rows IH ]; cbn [List.map In filter]; intros * H_nd H_r E_r; [ contradiction | ].
  inversion H_nd as [ | ? ? H_nin H_nd' ]; subst K.
  destruct (value_eqb (row_key ka v) (row_key ka r)) eqn:E.
  1:{ apply value_eqb_eq in E.
      assert (H_none : forall w, In w rows -> row_key ka w <> row_key ka r)
        by (intros w H_w E_w; apply H_nin; rewrite E, <- E_w; apply in_map; exact H_w).
      destruct H_r as [ <- | H_r ]; [ | exfalso; exact (H_none r H_r eq_refl) ].
      cbn [negb]. rewrite update_no_match by exact H_none.
      rewrite filter_all; [ reflexivity | ]. intros w H_w.
      apply Bool.negb_true_iff, Bool.not_true_iff_false. intro E_w. apply value_eqb_eq in E_w.
      exact (H_none w H_w E_w). }
  1:{ destruct H_r as [ <- | H_r ]; [ rewrite value_eqb_refl in E; discriminate | ].
      cbn [negb]. eapply perm_trans; [ apply perm_skip, (IH r); auto | apply perm_swap ]. }
Qed.

Lemma flat_map_singleton : forall A B (f : A -> B) l,
    flat_map (fun v => [f v]) l = map f l.
Proof.
  induction l; cbn; congruence.
Qed.

Ltac rewrite_flat_map_singleton :=
  repeat lazymatch goal with
    |- context[flat_map (fun v => [@?g v]) ?l] =>
      rewrite (flat_map_singleton _ _ g l)
    end.

Section WithWord.

  Section WithMap.
    Context {locals: map.map string value} {locals_ok: map.ok locals}.

    (* the flatmap's bound variable is the row the attribute is read from *)
    (* projecting an attribute out of well-typed records gives values of its type *)
    Lemma Forall_map_record_proj : forall (attr : string) (l : list value) tl t,
        Forall (fun v => type_of_value v (TRecord tl)) l ->
        access_record tl attr = Success t ->
        Forall (fun v => type_of_value v t)
          (List.map (fun v => match v with
                              | VRecord r => record_proj attr r
                              | _ => VUnit
                              end) l).
    Proof.
      intros * H_l H_attr. rewrite Forall_map, Forall_forall; intros v H_in.
      rewrite Forall_forall in H_l; apply H_l in H_in.
      invert_type_of_value_clear.
      eapply record_proj_sound; eauto using access_record_sound.
      (* the record's field names are the type's field names *)
      lazymatch goal with
        H: Forall2 _ _ _ |- _ =>
          apply Forall2_split in H as [H _]; apply Forall2_fst_eq in H; rewrite H
      end; auto.
    Qed.

    Lemma map_proj_put : forall (attr : string) (env : locals) y l,
        List.map (fun v => match get_local (map.put env y v) y with
                           | VRecord r => record_proj attr r
                           | _ => VUnit
                           end) l
        = List.map (fun v => match v with
                             | VRecord r => record_proj attr r
                             | _ => VUnit
                             end) l.
    Proof.
      intros. apply map_ext; intros.
      unfold get_local. rewrite map.get_put_same. reflexivity.
    Qed.

    Lemma filter_pred_neq : forall (attr : string) (store env : locals) y k l,
        free_immut_in y k = false ->
        filter (fun v => match interp_expr store (map.put env y v)
                                 (EUnop ONot (EBinop OEq (EAccess (EVar y) attr) k)) with
                         | VBool b => b
                         | _ => false
                         end) l
        = filter (fun v => negb (value_eqb
                                   (match v with
                                    | VRecord r => record_proj attr r
                                    | _ => VUnit
                                    end)
                                   (interp_expr store env k))) l.
    Proof.
      intros. apply In_filter_ext; intros.
      cbn [interp_expr interp_unop interp_binop].
      unfold get_local. rewrite map.get_put_same.
      rewrite <- not_free_immut_put_sem; auto.
    Qed.

    Lemma interp_EVar : forall (store env : locals) y,
        interp_expr store env (EVar y) = get_local env y.
    Proof. reflexivity. Qed.

    Lemma interp_EOptMatch : forall (store env : locals) e e_none y e_some,
        interp_expr store env (EOptMatch e e_none y e_some) =
          match interp_expr store env e with
          | VOption (Some v) => interp_expr store (map.put env y v) e_some
          | VOption None => interp_expr store env e_none
          | _ => VUnit
          end.
    Proof. reflexivity. Qed.

    Lemma interp_EIf : forall (store env : locals) e1 e2 e3,
        interp_expr store env (EIf e1 e2 e3) =
          match interp_expr store env e1 with
          | VBool b => if b then interp_expr store env e2 else interp_expr store env e3
          | _ => VUnit
          end.
    Proof. reflexivity. Qed.

    Lemma interp_EBinop : forall (store env : locals) o e1 e2,
        interp_expr store env (EBinop o e1 e2) =
          interp_binop o (interp_expr store env e1) (interp_expr store env e2).
    Proof.
      reflexivity.
    Qed.
    Lemma interp_EBagOf : forall (store env : locals) e,
        interp_expr store env (EUnop OBagOfList e) =
          match interp_expr store env e with
          | VList l => VBag (list_to_bag l)
          | _ => VUnit
          end.
    Proof. reflexivity. Qed.

    Lemma filter_pred_not_eq : forall (attr : string) (store env : locals) y k l,
        filter (fun v => match interp_expr store (map.put env y v)
                                 (EUnop ONot (EBinop OEq (EAccess (EVar y) attr) k)) with
                         | VBool b => b
                         | _ => false
                         end) l
        = filter (fun v => negb (match interp_expr store (map.put env y v)
                                         (EBinop OEq (EAccess (EVar y) attr) k) with
                                 | VBool b => b
                                 | _ => false
                                 end)) l.
    Proof.
      intros. apply In_filter_ext; intros.
      cbn [interp_expr interp_unop interp_binop]. reflexivity.
    Qed.

    Lemma interp_ESetOf : forall (store env : locals) e,
        interp_expr store env (EUnop OSetOfList e) =
          match interp_expr store env e with
          | VList l => VSet (list_to_set l)
          | _ => VUnit
          end.
    Proof.
      reflexivity.
    Qed.
    Lemma interp_flatmap_proj_set : forall (store env : locals) e y r t,
        interp_expr store env (flatmap_proj_set e y r t) =
          match interp_expr store env e with
          | VSet l =>
              VSet (list_to_set
                      (List.map (fun v => interp_expr store (map.put env y v) r) l))
          | _ => VUnit
          end.
    Proof.
      intros. cbn [interp_expr]. case_match; auto.
    Qed.

    Lemma interp_filter_list : forall (store env : locals) l x p t1 t2 g,
        (forall v, interp_expr store (map.put env x v) p = VBool (g v)) ->
        interp_expr store env (flatmap_filter_list l x p x t1 t2) =
          match interp_expr store env l with
          | VList vs => VList (filter g vs)
          | _ => VUnit
          end.
    Proof.
      intros * H. cbn [interp_expr]. destruct (interp_expr store env l); try reflexivity.
      f_equal. induction l0 as [ | v vs IH ]; cbn [flat_map filter]; [ reflexivity | ].
      rewrite H, IH. destruct (g v); cbn [interp_binop interp_atom]; unfold get_local;
        rewrite ?map.get_put_same; reflexivity.
    Qed.

    Lemma interp_eq_key : forall (store env : locals) x attr k v,
        free_immut_in x k = false ->
        interp_expr store (map.put env x v) (EBinop OEq (EAccess (EVar x) attr) k)
        = VBool (value_eqb (row_key attr v) (interp_expr store env k)).
    Proof.
      intros * H. cbn [interp_expr interp_binop]. unfold get_local; rewrite map.get_put_same.
      rewrite <- (not_free_immut_put_sem k x store env v H). reflexivity.
    Qed.

    Lemma interp_update_of : forall e l x ka k new (store env : locals),
        update_of e = Some (l, x, ka, k, new) ->
        interp_expr store env e =
          match interp_expr store env l with
          | VList vs =>
              VList (List.map (fun v => if value_eqb (row_key ka v) (interp_expr store env k)
                                        then interp_expr store (map.put env x v) new else v) vs)
          | _ => VUnit
          end.
    Proof.
      intros * H. apply update_of_spec in H as (t & -> & H_free).
      cbn [interp_expr]. destruct (interp_expr store env l); try reflexivity.
      f_equal. induction l0 as [ | v vs IH ]; [ reflexivity | ]. cbn [flat_map List.map].
      rewrite IH. cbn [interp_expr interp_binop interp_atom]. unfold get_local. rewrite map.get_put_same.
      rewrite <- (not_free_immut_put_sem k x store env v H_free).
      destruct (value_eqb _ _); reflexivity.
    Qed.

    Lemma interp_flatmap_filter_list : forall (store env : locals) e x p t1 t2,
        interp_expr store env (flatmap_filter_list e x p x t1 t2) =
          match interp_expr store env e with
          | VList l =>
              VList (filter (fun v => match interp_expr store (map.put env x v) p with
                                      | VBool b => b
                                      | _ => false
                                      end) l)
          | _ => VUnit
          end.
    Proof.
      intros. cbn [interp_expr]. destruct (interp_expr store env e); auto.
      f_equal. induction l as [| v l' IH]; auto.
      cbn [flat_map filter]. rewrite IH.
      unfold get_local. rewrite map.get_put_same.
      case_match; auto.
      destruct b; auto.
    Qed.

    Lemma interp_flatmap_filter_bag : forall (store env : locals) e x p t1 t2,
        interp_expr store env (flatmap_filter_bag e x p x t1 t2) =
          match interp_expr store env e with
          | VBag l =>
              VBag (list_to_bag
                      (filter (fun v => match interp_expr store (map.put env x v) p with
                                        | VBool b => b
                                        | _ => false
                                        end) (bag_to_list l)))
          | _ => VUnit
          end.
    Proof.
      intros. cbn [interp_expr]. case_match; auto.
      do 2 f_equal. induction (bag_to_list l) as [| v l' IH]; auto.
      cbn [flat_map filter]. rewrite IH.
      unfold get_local. rewrite map.get_put_same.
      case_match; auto.
      destruct b; auto.
    Qed.

    Lemma interp_flatmap_filter_set : forall (store env : locals) e x p t1 t2,
        interp_expr store env (flatmap_filter_set e x p x t1 t2) =
          match interp_expr store env e with
          | VSet l =>
              VSet (list_to_set
                      (filter (fun v => match interp_expr store (map.put env x v) p with
                                        | VBool b => b
                                        | _ => false
                                        end) l))
          | _ => VUnit
          end.
    Proof.
      intros. cbn [interp_expr]. case_match; auto.
      do 2 f_equal.
      lazymatch goal with H : interp_expr _ _ _ = VSet _ |- _ => clear H end.
      induction l as [| v l' IH]; auto.
      cbn [flat_map filter]. rewrite IH.
      unfold get_local. rewrite map.get_put_same.
      case_match; auto.
      destruct b; auto.
    Qed.

    Lemma interp_flatmap_proj_bag : forall (store env : locals) e x r t,
        interp_expr store env (flatmap_proj_bag e x r t) =
          match interp_expr store env e with
          | VBag l =>
              VBag (list_to_bag
                      (map (fun v => interp_expr store (map.put env x v) r) (bag_to_list l)))
          | _ => VUnit
          end.
    Proof.
      intros. cbn [interp_expr]. destruct (interp_expr store env e); reflexivity.
    Qed.

    Lemma interp_EACFold : forall (store env : locals) ag e,
        interp_expr store env (EACFold ag e) =
          let '(zr, op) := interp_aggr ag in
          match interp_expr store env e with
          | VBag l => fold_right op zr (bag_to_list l)
          | _ => VUnit
          end.
    Proof.
      reflexivity.
    Qed.
  End WithMap.

  Section WithTenv.
    Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.

    Lemma update_of_ty : forall (Gstore Genv : tenv) u l x ka k new t,
        update_of u = Some (l, x, ka, k, new) -> type_of Gstore Genv u t ->
        exists rt kt, t = TList (TRecord rt) /\ type_of Gstore Genv l (TList (TRecord rt)) /\
                        type_of Gstore (map.put Genv x (TRecord rt)) new (TRecord rt) /\
                        access_record rt ka = Success kt /\ type_of Gstore Genv k kt.
    Proof.
      intros * E H. apply update_of_spec in E as (t0 & -> & H_free).
      inversion H; subst.
      lazymatch goal with Hb : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion Hb; subst; clear Hb end.
      lazymatch goal with Hb : type_of_binop OCons _ _ _ |- _ => inversion Hb; subst; clear Hb end.
      lazymatch goal with Hb : type_of _ _ (EIf _ _ _) _ |- _ => inversion Hb; subst; clear Hb end.
      lazymatch goal with Hb : type_of _ _ (EVar _) _ |- _ => inversion Hb; subst; clear Hb end.
      rewrite map.get_put_same in *.
      lazymatch goal with Hb : Some _ = Some _ |- _ => injection Hb as Hb; subst end.
      lazymatch goal with Hb : type_of _ _ (EBinop OEq _ _) TBool |- _ => inversion Hb; subst; clear Hb end.
      lazymatch goal with Hb : type_of_binop OEq _ _ _ |- _ => inversion Hb; subst; clear Hb end.
      lazymatch goal with Hb : type_of _ _ (EAccess _ _) _ |- _ => inversion Hb; subst; clear Hb end.
      lazymatch goal with Hb : type_of _ _ (EVar _) _ |- _ => inversion Hb; subst; clear Hb end.
      rewrite map.get_put_same in *.
      lazymatch goal with Hb : Some _ = Some _ |- _ => injection Hb as Hb; subst end.
      do 2 eexists; split; [ reflexivity | ]. repeat split; try eassumption.
      eapply not_free_immut_put_ty; eassumption.
    Qed.
  End WithTenv.

  Lemma list_to_bag_filter_list_to_bag : forall P (l : list value),
      list_to_bag (filter P (bag_to_list (list_to_bag l))) = list_to_bag (filter P l).
  Proof.
    intros. apply Permutation_list_to_bag_eq, Permutation_filter; auto.
    apply list_to_bag_to_list_Permutation.
  Qed.
End WithWord.
