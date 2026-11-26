Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Permutation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* Definitions and lemmas shared by the index kinds *)

Definition tbl_has_attr (attr : string) (t : type) : bool :=
  match t with
  | TList (TRecord rt) => inb String.eqb attr (List.map fst rt)
  | _ => false
  end.

Definition eq_filter_of (e : expr) : option (string * expr * expr) :=
  match e with
  | flatmap_filter_bag (EUnop OBagOfList l) x (EBinop OEq (EAccess (EVar x1) attr) k) x2 _ _ =>
      if String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k) then Some (attr, l, k) else None
  | _ => None
  end.

Definition eq_filter_list_of (e : expr) : option (string * expr * expr) :=
  match e with
  | flatmap_filter_list l x (EBinop OEq (EAccess (EVar x1) attr) k) x2 _ _ =>
      if String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k) then Some (attr, l, k) else None
  | _ => None
  end.

Ltac inv_tys :=
  repeat match goal with
    | H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (EAtom _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (EUnop _ _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (EBinop _ _ _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (ETernop _ _ _ _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (EAccess (EVar _) _) _ |- _ => inversion H; subst; clear H
    | H : type_of _ _ (EOptMatch _ _ _ _) _ |- _ => inversion H; subst; clear H
    | H : type_of_atom _ _ |- _ => inversion H; subst; clear H
    | H : type_of_unop _ _ _ |- _ => inversion H; subst; clear H
    | H : type_of_binop _ _ _ _ |- _ => inversion H; subst; clear H
    | H : type_of_ternop _ _ _ _ _ |- _ => inversion H; subst; clear H
    | H : map.get (map.put _ ?x _) ?x = _ |- _ => rewrite map.get_put_same in H
    | H : map.get (map.put _ _ _) _ = _ |- _ => rewrite map.get_put_diff in H by (discriminate || congruence)
    | H : Some _ = Some _ |- _ => inversion H; subst; clear H
    end.

Ltac split_conds :=
  repeat match goal with
    | H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ]
    | H : negb _ = true |- _ => apply Bool.negb_true_iff in H
    | H : (_ =? _) = true |- _ => apply String.eqb_eq in H; subst
    | H : (_ =? _) = false |- _ => apply String.eqb_neq in H
    | H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst
    end.

Lemma eq_filter_of_spec : forall e attr l k,
    eq_filter_of e = Some (attr, l, k) ->
    exists x t1 t2,
      e = flatmap_filter_bag (EUnop OBagOfList l) x (EBinop OEq (EAccess (EVar x) attr) k) x t1 t2 /\
        free_immut_in x k = false.
Proof.
  unfold eq_filter_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <-. split_conds. eauto.
Qed.

Lemma eq_filter_list_of_spec : forall e attr l k,
    eq_filter_list_of e = Some (attr, l, k) ->
    exists x t1 t2,
      e = flatmap_filter_list l x (EBinop OEq (EAccess (EVar x) attr) k) x t1 t2 /\
        free_immut_in x k = false.
Proof.
  unfold eq_filter_list_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <-. split_conds. eauto.
Qed.

Definition index_cond (p : expr) : bool :=
  match p with
  | EBinop OEq (EAccess (EVar _) _) _ => true
  | EBinop OLess (EAccess (EVar _) _) _ => true
  | EUnop ONot (EBinop OLess (EAccess (EVar _) _) _) => true
  | EBinop OAnd (EUnop ONot (EBinop OLess (EAccess (EVar _) _) _)) (EBinop OLess (EAccess (EVar _) _) _) => true
  | _ => false
  end.

(* The rows of l satisfying p, for a fold that does not see their order: as a bag
   when p is an equality or a range on an attribute, so that an index may serve them *)
Definition rows_where (l : expr) (x : string) (p : expr) (t1 t2 : option type) : expr :=
  if index_cond p then ESort LikeBag (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2)
  else flatmap_filter_list l x p x t1 t2.

(* The rows of l satisfying p replaced by new, which reads the row as x, with x
   and new clear of the binders of the index bodies *)
Definition map_if_of (e : expr) : option (expr * string * expr * expr * option type) :=
  match e with
  | EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x')) (EAtom (ANil t))) =>
      if String.eqb x x' && negb (String.eqb x "_tup") && negb (String.eqb x "_acc")
         && negb (free_immut_in "_tup" new) && negb (free_immut_in "_acc" new)
      then Some (l, x, p, new, t) else None
  | _ => None
  end.

Lemma map_if_of_spec : forall e l x p new t,
    map_if_of e = Some (l, x, p, new, t) ->
    e = EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t))) /\
      x <> "_tup" /\ x <> "_acc" /\ free_immut_in "_tup" new = false /\ free_immut_in "_acc" new = false.
Proof.
  unfold map_if_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <-. split_conds. auto 6.
Qed.

Lemma filter_partition : forall (g : value -> bool) l, Permutation l (filter g l ++ filter (fun v => negb (g v)) l).
Proof.
  induction l as [ | v l IH ]; cbn [filter]; [ constructor | ].
  destruct (g v); cbn [negb app]; [ apply perm_skip, IH | ].
  eapply perm_trans; [ apply perm_skip, IH | apply Permutation_middle ].
Qed.

Lemma map_if_partition : forall (g : value -> bool) (f : value -> value) l,
    Permutation (List.map (fun v => if g v then f v else v) l)
      (List.map f (filter g l) ++ filter (fun v => negb (g v)) l).
Proof.
  induction l as [ | v l IH ]; cbn [List.map filter]; [ constructor | ].
  destruct (g v); cbn [negb List.map app]; [ apply perm_skip, IH | ].
  eapply perm_trans; [ apply perm_skip, IH | apply Permutation_middle ].
Qed.

Lemma empty_bag_ty : forall t tr, type_of_atom (ANil t) (TList tr) -> type_of_atom (AEmptyBag t) (TBag tr).
Proof.
  intros * H. inversion H; subst; constructor; assumption.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma access_record_ty_wf : forall rt attr kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt -> type_wf kt.
  Proof.
    intros * H_wf H_a.
    replace kt with (get_attr_type rt attr) by (unfold get_attr_type; rewrite H_a; reflexivity).
    apply get_attr_type_ty_wf; exact H_wf.
  Qed.

  Lemma interp_EFold : forall (store env : locals) l d x y body,
      interp_expr store env (EFold l d x y body) =
        match interp_expr store env l with
        | VList vs => fold_right (fun v a => interp_expr store (map.put (map.put env x v) y a) body)
                        (interp_expr store env d) vs
        | _ => VUnit
        end.
  Proof. reflexivity. Qed.

  Lemma interp_filter_bag : forall (store env : locals) l x p t1 t2 g,
      (forall v, interp_expr store (map.put env x v) p = VBool (g v)) ->
      interp_expr store env (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2) =
        match interp_expr store env l with
        | VList vs => VBag (list_to_bag (filter g vs))
        | _ => VUnit
        end.
  Proof.
    intros * H. cbn [interp_expr]. destruct (interp_expr store env l); try reflexivity.
    cbn [interp_unop]. rewrite <- list_to_bag_filter_list_to_bag. do 2 f_equal.
    generalize (bag_to_list (list_to_bag l0)).
    induction l1 as [ | v vs IH ]; cbn [flat_map filter]; [ reflexivity | ].
    rewrite H, IH. destruct (g v); cbn [interp_binop interp_atom]; unfold get_local;
      rewrite ?map.get_put_same; reflexivity.
  Qed.

  Lemma interp_eq_filter : forall e attr l k (store env : locals),
      eq_filter_of e = Some (attr, l, k) ->
      interp_expr store env e =
        match interp_expr store env l with
        | VList vs => VBag (list_to_bag (filter (fun v => value_eqb (row_key attr v) (interp_expr store env k)) vs))
        | _ => VUnit
        end.
  Proof.
    intros * H. apply eq_filter_of_spec in H as (x & t1 & t2 & -> & H_free).
    apply interp_filter_bag. intros; apply interp_eq_key; exact H_free.
  Qed.

  Lemma interp_eq_filter_list : forall e attr l k (store env : locals),
      eq_filter_list_of e = Some (attr, l, k) ->
      interp_expr store env e =
        match interp_expr store env l with
        | VList vs => VList (filter (fun v => value_eqb (row_key attr v) (interp_expr store env k)) vs)
        | _ => VUnit
        end.
  Proof.
    intros * H. apply eq_filter_list_of_spec in H as (x & t1 & t2 & -> & H_free).
    apply interp_filter_list. intros; apply interp_eq_key; exact H_free.
  Qed.

  Lemma filter_ty_inv : forall (Gstore Genv : tenv) l x p t1 t2 t,
      type_of Gstore Genv (flatmap_filter_list l x p x t1 t2) t ->
      exists tr, t = TList tr /\ type_of Gstore Genv l (TList tr) /\ type_of Gstore (map.put Genv x tr) p TBool.
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    rewrite map.get_put_same in *.
    lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
    eauto.
  Qed.

  Lemma filter_bag_ty_inv : forall (Gstore Genv : tenv) l x p t1 t2 t,
      type_of Gstore Genv (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2) t ->
      exists tr, t = TBag tr /\ type_of Gstore Genv l (TList tr) /\ type_of Gstore (map.put Genv x tr) p TBool.
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OBagInsert _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OBagInsert _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    rewrite map.get_put_same in *.
    lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EUnop OBagOfList _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop OBagOfList _ _ |- _ => inversion H; subst; clear H end.
    eauto.
  Qed.

  Lemma key_cond_ty_inv : forall (Gstore Genv : tenv) x attr k tr,
      type_of Gstore (map.put Genv x tr) (EBinop OEq (EAccess (EVar x) attr) k) TBool ->
      free_immut_in x k = false ->
      exists rt kt, tr = TRecord rt /\ access_record rt attr = Success kt /\ type_of Gstore Genv k kt.
  Proof.
    intros * H H_free. inv_tys.
    do 2 eexists; split; [ reflexivity | split; [ eassumption | ] ].
    eapply not_free_immut_put_ty; eassumption.
  Qed.

  Lemma eq_filter_ty_inv : forall (Gstore Genv : tenv) e attr l k t,
      eq_filter_of e = Some (attr, l, k) -> type_of Gstore Genv e t ->
      exists rt kt, t = TBag (TRecord rt) /\ type_of Gstore Genv l (TList (TRecord rt)) /\
                      access_record rt attr = Success kt /\ type_of Gstore Genv k kt.
  Proof.
    intros * H H_e. apply eq_filter_of_spec in H as (x & t1 & t2 & -> & H_free).
    apply filter_bag_ty_inv in H_e as (tr & -> & H_l & H_p).
    destruct (key_cond_ty_inv _ _ _ _ _ _ H_p H_free) as (rt & kt & -> & H_a & H_k).
    eauto 7.
  Qed.
  Lemma eq_filter_list_ty_inv : forall (Gstore Genv : tenv) e attr l k t,
      eq_filter_list_of e = Some (attr, l, k) -> type_of Gstore Genv e t ->
      exists rt kt, t = TList (TRecord rt) /\ type_of Gstore Genv l (TList (TRecord rt)) /\
                      access_record rt attr = Success kt /\ type_of Gstore Genv k kt.
  Proof.
    intros * H H_e. apply eq_filter_list_of_spec in H as (x & t1 & t2 & -> & H_free).
    apply filter_ty_inv in H_e as (tr & -> & H_l & H_p).
    destruct (key_cond_ty_inv _ _ _ _ _ _ H_p H_free) as (rt & kt & -> & H_a & H_k).
    eauto 7.
  Qed.

  Lemma interp_cond_in : forall (Gstore Genv : tenv) (store env : locals) x p tr vs,
      tenv_wf Gstore -> tenv_wf Genv -> type_wf tr -> locals_wf Gstore store -> locals_wf Genv env ->
      type_of Gstore (map.put Genv x tr) p TBool -> Forall (fun v => type_of_value v tr) vs ->
      exists g, forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v).
  Proof.
    intros * H_Gs H_Ge H_tr H_str H_env H_p H_vs.
    exists (fun v => match interp_expr store (map.put env x v) p with VBool b => b | _ => false end).
    intros v H_in. rewrite Forall_forall in H_vs.
    assert (H_t : type_of_value (interp_expr store (map.put env x v) p) TBool).
    1:{ eapply type_sound; [ exact H_p | exact H_Gs | apply tenv_wf_step; assumption | exact H_str | ].
        apply locals_wf_step; auto. }
    destruct (interp_expr store (map.put env x v) p); inversion H_t; reflexivity.
  Qed.

  Lemma interp_map_if_in : forall (store env : locals) l x p new t g vs,
      interp_expr store env l = VList vs ->
      (forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v)) ->
      interp_expr store env (EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t)))) =
        VList (List.map (fun v => if g v then interp_expr store (map.put env x v) new else v) vs).
  Proof.
    intros * E H. cbn [interp_expr]. rewrite E. f_equal. clear E.
    induction vs as [ | v vs IH ]; cbn [flat_map List.map]; [ reflexivity | ].
    rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption).
    destruct (g v); cbn [interp_binop interp_atom]; unfold get_local; rewrite ?map.get_put_same; reflexivity.
  Qed.

  Lemma interp_filter_list_in : forall (store env : locals) l x p t1 t2 g vs,
      interp_expr store env l = VList vs ->
      (forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v)) ->
      interp_expr store env (flatmap_filter_list l x p x t1 t2) = VList (filter g vs).
  Proof.
    intros * E H. cbn [interp_expr]. rewrite E. f_equal. clear E.
    induction vs as [ | v vs IH ]; cbn [flat_map filter]; [ reflexivity | ].
    rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption).
    destruct (g v); cbn [interp_binop interp_atom]; unfold get_local; rewrite ?map.get_put_same; reflexivity.
  Qed.

  Lemma interp_filter_bag_in : forall (store env : locals) l x p t1 t2 g vs,
      interp_expr store env l = VList vs ->
      (forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v)) ->
      interp_expr store env (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2) = VBag (list_to_bag (filter g vs)).
  Proof.
    intros * E H. cbn [interp_expr]. rewrite E. cbn [interp_unop].
    rewrite <- list_to_bag_filter_list_to_bag. do 2 f_equal.
    assert (H' : forall v, In v (bag_to_list (list_to_bag vs)) -> interp_expr store (map.put env x v) p = VBool (g v)).
    1:{ intros v H_in. apply H. eapply Permutation_in; [ apply list_to_bag_to_list_Permutation | exact H_in ]. }
    clear E H. revert H'. generalize (bag_to_list (list_to_bag vs)). intros ws H'.
    induction ws as [ | v ws IH ]; cbn [flat_map filter]; [ reflexivity | ].
    rewrite H' by (left; reflexivity). rewrite IH by (intros; apply H'; right; assumption).
    destruct (g v); cbn [interp_binop interp_atom]; unfold get_local; rewrite ?map.get_put_same; reflexivity.
  Qed.

  Lemma interp_rows_where : forall (store env : locals) l x p t1 t2 g vs,
      interp_expr store env l = VList vs ->
      (forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v)) ->
      exists rs, interp_expr store env (rows_where l x p t1 t2) = VList rs /\ Permutation rs (filter g vs).
  Proof.
    intros * E H. unfold rows_where. destruct (index_cond p).
    1:{ eexists; split; [ | apply list_to_bag_to_list_Permutation ].
        change (interp_expr store env (ESort LikeBag ?e))
          with (match interp_expr store env e with VBag b => VList (bag_to_list b) | _ => VUnit end).
        rewrite (interp_filter_bag_in _ _ _ _ _ _ _ g vs E H). reflexivity. }
    1: eexists; split; [ apply interp_filter_list_in; eassumption | reflexivity ].
  Qed.

  Lemma rows_where_ty : forall (Gstore Genv : tenv) l x p t1 t2 tr,
      type_of Gstore Genv (flatmap_filter_list l x p x t1 t2) (TList tr) ->
      type_of Gstore Genv (rows_where l x p t1 t2) (TList tr).
  Proof.
    intros * H. unfold rows_where. destruct (index_cond p); [ | exact H ].
    inversion H; subst.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    repeat lazymatch goal with H : type_of _ _ (EAtom _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    rewrite map.get_put_same in *.
    lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
    apply TyESort_Bag. apply TyEFlatmap_Bag with (t1 := tr).
    1: econstructor; [ constructor | eassumption ].
    apply TyEIf; [ assumption | | constructor; apply empty_bag_ty; assumption ].
    apply TyEBinop with (t1 := TBag tr) (t2 := tr);
      [ constructor | constructor; apply empty_bag_ty; assumption | constructor; apply map.get_put_same ].
  Qed.

  Lemma filter_cond_ty : forall (Gstore Genv : tenv) l x p p' t1 t2 t,
      type_of Gstore Genv (flatmap_filter_list l x p x t1 t2) t ->
      (forall tr, type_of Gstore (map.put Genv x tr) p TBool -> type_of Gstore (map.put Genv x tr) p' TBool) ->
      type_of Gstore Genv (flatmap_filter_list l x p' x t1 t2) t.
  Proof.
    intros * H H_p. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    econstructor; [ eassumption | constructor; auto ].
  Qed.
End WithMap.
