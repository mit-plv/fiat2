Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List.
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

Definition row_key (attr : string) (v : value) : value :=
  match v with
  | VRecord r => record_proj attr r
  | _ => VUnit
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

  Lemma interp_eq_key : forall (store env : locals) x attr k v,
      free_immut_in x k = false ->
      interp_expr store (map.put env x v) (EBinop OEq (EAccess (EVar x) attr) k)
      = VBool (value_eqb (row_key attr v) (interp_expr store env k)).
  Proof.
    intros * H. cbn [interp_expr interp_binop]. unfold get_local; rewrite map.get_put_same.
    rewrite <- (not_free_immut_put_sem k x store env v H). reflexivity.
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
End WithMap.
