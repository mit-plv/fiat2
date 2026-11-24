Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.TransfUtils fiat2.Invariant fiat2.index.IndexInterface fiat2.index.IndexUtils
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A dictionary index on one attribute, from each key to the bag of rows with
   that key.  Only the read rule replaces an index by the stored one; the
   other rules rewrite the program into an index of the table for it. *)

Definition dict_body (attr tup acc b : string) (tb : option type) : expr :=
  ETernop OInsert (EVar acc) (EAccess (EVar tup) attr)
    (EBinop OBagInsert
       (EOptMatch (EBinop OLookup (EVar acc) (EAccess (EVar tup) attr))
          (EAtom (AEmptyBag tb)) b (EVar b))
       (EVar tup)).

Definition dict_fold (attr : string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (dict_body attr "_tup" "_acc" "_b" None).

Definition dict_ty (kt : type) (rt : list (string * type)) : type :=
  TDict Unranged kt (TBag (TRecord rt)).

Definition dict_idx_ty (attr : string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => dict_ty (get_attr_type rt attr) rt
  | _ => TUnit
  end.

Definition dict_idx (attr : string) : IndexInterface.index :=
  IndexInterface.mk "_h" (dict_fold attr (EVar "_h")) (dict_idx_ty attr) (tbl_has_attr attr).

(* The attribute of an index built from scratch, from the start and step of
   its fold, with any binder names *)
Definition dict_body_attr (d : expr) (tup acc : string) (body : expr) : option string :=
  match d, body with
  | EAtom (AEmptyDict Unranged _),
    ETernop OInsert (EVar acc1) (EAccess (EVar tup1) attr)
      (EBinop OBagInsert
         (EOptMatch (EBinop OLookup (EVar acc2) (EAccess (EVar tup2) attr'))
            (EAtom (AEmptyBag _)) b (EVar b'))
         (EVar tup3)) =>
      if negb (String.eqb tup acc) && forallb (String.eqb tup) [tup1; tup2; tup3]
         && forallb (String.eqb acc) [acc1; acc2] && String.eqb b b' && String.eqb attr attr'
      then Some attr else None
  | _, _ => None
  end.

(* The attribute and the rows of an index built from scratch *)
Definition dict_fold_of (e : expr) : option (string * expr) :=
  match e with
  | EFold l d tup acc body => option_map (fun attr => (attr, l)) (dict_body_attr d tup acc body)
  | _ => None
  end.

Definition fold_cons_head (e : expr) : expr :=
  match e with
  | EFold (EBinop OCons r l) d x acc body =>
      if negb (String.eqb x acc) && negb (free_immut_in acc r)
      then ELet (EFold l d x acc body) acc (ELet r x body)
      else e
  | _ => e
  end.

Definition dict_snoc_of (e : expr) : option (expr * expr) :=
  match e with
  | EFold (EBinop OConcat l (EBinop OCons r (EAtom (ANil _)))) d x acc body =>
      match dict_body_attr d x acc body with
      | Some _ => Some (l, r)
      | None => None
      end
  | _ => None
  end.

(* The index does not depend on the order of the rows *)
Definition dict_snoc_head (e : expr) : expr :=
  match dict_snoc_of e with
  | Some (l, r) => match e with
                   | EFold _ d x acc body => EFold (EBinop OCons r l) d x acc body
                   | _ => e
                   end
  | None => e
  end.

Definition dict_delete_of (e : expr) : option (string * expr * expr) :=
  match dict_fold_of e with
  | Some (attr, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x1) attr') k)) x2 _ _) =>
      if String.eqb attr attr' && String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k)
      then Some (attr, l, k) else None
  | _ => None
  end.

Definition dict_delete_head (e : expr) : expr :=
  match dict_delete_of e with
  | Some (attr, l, k) => EBinop ODelete (dict_fold attr l) k
  | None => e
  end.

Definition dict_remove_body (attr tup acc b : string) : expr :=
  EOptMatch (EBinop OLookup (EVar acc) (EAccess (EVar tup) attr)) (EVar acc) b
    (ELet (EBinop OBagDiff (EVar b) (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar tup))) b
       (EIf (EBinop OEq (EVar b) (EAtom (AEmptyBag None)))
          (EBinop ODelete (EVar acc) (EAccess (EVar tup) attr))
          (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar b)))).

Definition dict_remove_of (e : expr) : option (string * expr * string * expr * option type * option type) :=
  match dict_fold_of e with
  | Some (attr, flatmap_filter_list l x (EUnop ONot p) x' t1 t2) =>
      if String.eqb x x' then Some (attr, l, x, p, t1, t2) else None
  | _ => None
  end.

(* Each row the filter drops is taken out of its bucket, and an emptied bucket out of the index *)
Definition dict_remove_head (e : expr) : expr :=
  match dict_remove_of e with
  | Some (attr, l, x, p, t1, t2) =>
      EFold (flatmap_filter_list l x p x t1 t2) (dict_fold attr l) "_tup" "_acc"
        (dict_remove_body attr "_tup" "_acc" "_b")
  | None => e
  end.

Definition dict_update_of (e : expr) : option (string * expr * string * expr * expr * option type) :=
  match dict_fold_of e with
  | Some (attr, EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x')) (EAtom (ANil t)))) =>
      if String.eqb x x' && negb (String.eqb x "_tup") && negb (String.eqb x "_acc")
         && negb (free_immut_in "_tup" new) && negb (free_immut_in "_acc" new)
      then Some (attr, l, x, p, new, t) else None
  | _ => None
  end.

Definition dict_update_body (attr x : string) (new : expr) : expr :=
  ELet (dict_remove_body attr "_tup" "_acc" "_b") "_acc"
    (ELet (ELet (EVar "_tup") x new) "_tup" (dict_body attr "_tup" "_acc" "_b" None)).

(* Each row the update changes is taken out of its bucket, and its new version put into its own *)
Definition dict_update_head (e : expr) : expr :=
  match dict_update_of e with
  | Some (attr, l, x, p, new, t) =>
      EFold (flatmap_filter_list l x p x t t) (dict_fold attr l) "_tup" "_acc" (dict_update_body attr x new)
  | None => e
  end.

Definition eq_filter_to_lookup (e : expr) : expr :=
  match eq_filter_of e with
  | Some (attr, l, k) => EOptMatch (EBinop OLookup (dict_fold attr l) k) (EAtom (AEmptyBag None)) "_b" (EVar "_b")
  | None => e
  end.

Definition dict_aux_of (attr : string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match dict_fold_of ti with
      | Some (attr', EVar h') =>
          if String.eqb attr attr' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored index of the rows l on attr, if the context has one *)
Fixpoint dict_aux (ictx : list invariant) (attr : string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match dict_aux_of attr l i with
                 | Some aux => Some aux
                 | None => dict_aux ictx attr l
                 end
  end.

Definition dict_read_head (ictx : list invariant) (e : expr) : expr :=
  match dict_fold_of e with
  | Some (attr, l) => match dict_aux ictx attr l with
                      | Some aux => aux
                      | None => e
                      end
  | None => e
  end.

Definition has_dict_for (ictx : list invariant) (e : expr) : bool :=
  match eq_filter_of e with
  | Some (attr, l, _) => match dict_aux ictx attr l with
                         | Some _ => true
                         | None => false
                         end
  | None => false
  end.

Definition bucket (k : value) (d : list (value * value)) : value :=
  match dict_lookup k d with
  | Some b => b
  | None => VBag nil
  end.

Definition dict_step (attr : string) (v acc : value) : value :=
  match acc with
  | VDict d => VDict (dict_insert (row_key attr v) (interp_binop OBagInsert (bucket (row_key attr v) d) v) d)
  | _ => VUnit
  end.

Definition dict_of (attr : string) (v : value) : value :=
  match v with
  | VList l => fold_right (dict_step attr) (VDict nil) l
  | _ => VUnit
  end.

Definition dict_remove_step (attr : string) (v acc : value) : value :=
  match acc with
  | VDict d =>
      match dict_lookup (row_key attr v) d with
      | Some b =>
          let b' := interp_binop OBagDiff b (VBag (bag_insert v nil)) in
          if value_eqb b' (VBag nil) then VDict (dict_delete (row_key attr v) d)
          else VDict (dict_insert (row_key attr v) b' d)
      | None => acc
      end
  | _ => VUnit
  end.

Definition opt_bag (vs : list value) : option value :=
  match vs with
  | nil => None
  | _ => Some (VBag (list_to_bag vs))
  end.

Lemma dict_fold_of_spec : forall e attr l,
    dict_fold_of e = Some (attr, l) ->
    exists a tup acc b tb,
      e = EFold l (EAtom (AEmptyDict Unranged a)) tup acc (dict_body attr tup acc b tb) /\ tup <> acc.
Proof.
  unfold dict_fold_of, dict_body_attr, option_map; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-.
  repeat lazymatch goal with Hs : Some _ = Some _ |- _ => injection Hs as Hs; subst end.
  cbn [forallb] in *. rewrite !Bool.andb_true_r in *. split_conds.
  do 5 eexists; split; [ reflexivity | assumption ].
Qed.

Lemma dict_fold_of_attr : forall l d x acc body attr,
    dict_body_attr d x acc body = Some attr -> dict_fold_of (EFold l d x acc body) = Some (attr, l).
Proof.
  intros * H. cbn [dict_fold_of]. rewrite H. reflexivity.
Qed.

Lemma dict_snoc_of_spec : forall e l r,
    dict_snoc_of e = Some (l, r) ->
    exists t d x acc body attr,
      e = EFold (EBinop OConcat l (EBinop OCons r (EAtom (ANil t)))) d x acc body /\
        dict_body_attr d x acc body = Some attr.
Proof.
  unfold dict_snoc_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-. eauto 8.
Qed.

Lemma dict_fold_of_dict_fold : forall attr l, dict_fold_of (dict_fold attr l) = Some (attr, l).
Proof.
  intros. unfold dict_fold_of, dict_body_attr, dict_fold, dict_body. cbn [forallb negb option_map].
  rewrite !String.eqb_refl. reflexivity.
Qed.

Lemma dict_delete_of_spec : forall e attr l k,
    dict_delete_of e = Some (attr, l, k) ->
    exists x t1 t2,
      dict_fold_of e = Some (attr, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x) attr) k)) x t1 t2)
      /\ free_immut_in x k = false.
Proof.
  unfold dict_delete_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <-. split_conds. eauto.
Qed.

Lemma dict_remove_of_spec : forall e attr l x p t1 t2,
    dict_remove_of e = Some (attr, l, x, p, t1, t2) ->
    dict_fold_of e = Some (attr, flatmap_filter_list l x (EUnop ONot p) x t1 t2).
Proof.
  unfold dict_remove_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  rewrite String.eqb_eq in *. injection H as <- <- <- <- <- <-. subst. reflexivity.
Qed.

Lemma dict_update_of_spec : forall e attr l x p new t,
    dict_update_of e = Some (attr, l, x, p, new, t) ->
    dict_fold_of e = Some (attr, EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t)))) /\
      x <> "_tup" /\ x <> "_acc" /\ free_immut_in "_tup" new = false /\ free_immut_in "_acc" new = false.
Proof.
  unfold dict_update_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <- <-. split_conds. auto 6.
Qed.

Lemma dict_aux_spec : forall ictx attr l aux,
    dict_aux ictx attr l = Some aux ->
    exists tbl id_path aux_path h ti,
      In (IndexInv tbl id_path aux_path h ti) ictx /\ dict_fold_of ti = Some (attr, EVar h) /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [dict_aux]; intros * H; [ discriminate | ].
  destruct (dict_aux_of attr l i) eqn:E.
  1:{ injection H as <-. unfold dict_aux_of in E.
      repeat (destruct_match_hyp; try discriminate).
      injection E as <-. split_conds.
      do 5 eexists; split; [ left; reflexivity | ]. eauto. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & ti & H_in & H_rest).
      do 5 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma dict_fold_ty : forall (Gstore Genv : tenv) attr l rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      type_of Gstore Genv l (TList (TRecord rt)) ->
      type_of Gstore Genv (dict_fold attr l) (dict_ty kt rt).
  Proof.
    unfold dict_fold, dict_body, dict_ty; intros * H_wf H_a H_l.
    pose proof (access_record_ty_wf _ _ _ H_wf H_a) as H_kt.
    econstructor; [ exact H_l | constructor; constructor; [ exact H_kt | constructor; exact H_wf ] | ].
    assert (H_tup : map.get (map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (TDict Unranged kt (TBag (TRecord rt)))) "_tup"
                    = Some (TRecord rt))
      by (rewrite map.get_put_diff by discriminate; apply map.get_put_same).
    assert (H_acc : map.get (map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (TDict Unranged kt (TBag (TRecord rt)))) "_acc"
                    = Some (TDict Unranged kt (TBag (TRecord rt))))
      by apply map.get_put_same.
    econstructor; [ constructor | constructor; exact H_acc | econstructor; [ constructor; exact H_tup | exact H_a ] | ].
    econstructor; [ constructor | | constructor; exact H_tup ].
    econstructor.
    1: econstructor; [ constructor | constructor; exact H_acc | econstructor; [ constructor; exact H_tup | exact H_a ] ].
    1: constructor; constructor; exact H_wf.
    1: constructor; apply map.get_put_same.
  Qed.

  #[global] Instance dict_idx_ok (attr : string) : ok (dict_idx attr).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty dict_idx].
    intros t H_wf H_is. unfold tbl_has_attr in H_is.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    rewrite inb_true_iff in H_is. apply In_access_record in H_is as [ kt H_a ].
    inversion H_wf; subst. cbn [dict_idx_ty].
    replace (get_attr_type rt attr) with kt by (unfold get_attr_type; rewrite H_a; reflexivity).
    apply dict_fold_ty; auto. constructor. apply map.get_put_same.
  Qed.

  Lemma dict_fold_of_ty : forall (Gstore Genv : tenv) e attr l t,
      dict_fold_of e = Some (attr, l) -> type_of Gstore Genv e t ->
      exists rt kt, type_of Gstore Genv l (TList (TRecord rt)) /\ access_record rt attr = Success kt /\
                      t = dict_ty kt rt.
  Proof.
    intros * H_e H_t. apply dict_fold_of_spec in H_e as (a & tup & acc & b & tb & -> & H_ne).
    inversion H_t; subst. unfold dict_body in *. inv_tys.
    all: do 2 eexists; split; [ eassumption | split; [ eassumption | reflexivity ] ].
  Qed.

  Lemma interp_dict_body : forall attr tup acc b tb (store env : locals) v a,
      map.get env tup = Some v -> map.get env acc = Some a ->
      interp_expr store env (dict_body attr tup acc b tb) = dict_step attr v a.
  Proof.
    intros * H_tup H_acc. unfold dict_body; cbn [interp_expr]. unfold get_local; rewrite H_tup, H_acc.
    destruct a; try reflexivity. cbn [interp_binop interp_ternop interp_atom].
    change (match v with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr v).
    unfold dict_step, bucket. destruct (dict_lookup (row_key attr v) l); [ | reflexivity ].
    rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma interp_dict_fold_of : forall e attr l (store env : locals),
      dict_fold_of e = Some (attr, l) ->
      interp_expr store env e = dict_of attr (interp_expr store env l).
  Proof.
    intros * H. apply dict_fold_of_spec in H as (a & tup & acc & b & tb & -> & H_ne).
    rewrite interp_EFold. destruct (interp_expr store env l); try reflexivity. cbn [dict_of].
    change (interp_expr store env (EAtom (AEmptyDict Unranged a))) with (VDict nil).
    apply fold_right_ext; intros v a'. apply interp_dict_body.
    1: rewrite map.get_put_diff by congruence; apply map.get_put_same.
    1: apply map.get_put_same.
  Qed.

  Lemma fold_dict_step_sorted : forall attr l,
      exists d, fold_right (dict_step attr) (VDict nil) l = VDict d /\
                  StronglySorted (fun p p' => is_true (dict_entry_leb p p')) d.
  Proof.
    induction l as [ | v l (d & E & H_s) ]; cbn [fold_right].
    1: exists nil; split; [ reflexivity | constructor ].
    rewrite E. cbn [dict_step]. eexists; split; [ reflexivity | apply dict_insert_preserve_SSorted; exact H_s ].
  Qed.

  Lemma fold_dict_step_bucket : forall attr l k d,
      fold_right (dict_step attr) (VDict nil) l = VDict d ->
      bucket k d = VBag (list_to_bag (filter (fun v => value_eqb (row_key attr v) k) l)).
  Proof.
    induction l as [ | v l IH ]; cbn [fold_right]; intros k d H.
    1: injection H as <-; reflexivity.
    destruct (fold_dict_step_sorted attr l) as (d0 & E0 & _). rewrite E0 in H.
    cbn [dict_step] in H. injection H as <-. specialize (IH k d0 E0).
    cbn [filter]. destruct (value_eqb (row_key attr v) k) eqn:E.
    1:{ apply value_eqb_eq in E; subst k. unfold bucket at 1. rewrite dict_lookup_insert_same, IH.
        reflexivity. }
    1:{ unfold bucket at 1. rewrite dict_lookup_insert_diff; [ exact IH | ].
        intros ->. rewrite value_eqb_refl in E; discriminate. }
  Qed.

  Lemma fold_dict_step_delete : forall attr l k,
      fold_right (dict_step attr) (VDict nil) (filter (fun v => negb (value_eqb (row_key attr v) k)) l)
      = match fold_right (dict_step attr) (VDict nil) l with
        | VDict d => VDict (dict_delete k d)
        | _ => VUnit
        end.
  Proof.
    induction l as [ | v l IH ]; intros k; cbn [filter fold_right].
    1: reflexivity.
    destruct (fold_dict_step_sorted attr l) as (d0 & E0 & H_s). rewrite E0 in IH |- *.
    cbn [dict_step]. destruct (value_eqb (row_key attr v) k) eqn:E; cbn [negb].
    1:{ apply value_eqb_eq in E; subst k. rewrite IH, dict_delete_insert_same by exact H_s. reflexivity. }
    1:{ assert (H_ne : k <> row_key attr v) by (intros ->; rewrite value_eqb_refl in E; discriminate).
        cbn [fold_right]. rewrite IH. cbn [dict_step].
        rewrite dict_delete_insert_diff by assumption.
        unfold bucket. rewrite dict_lookup_delete_diff by congruence. reflexivity. }
  Qed.

  Lemma fold_dict_step_wf : forall attr l,
      exists d, fold_right (dict_step attr) (VDict nil) l = VDict d /\ dict_wf d.
  Proof.
    induction l as [ | v l (d & E & H_wf) ]; cbn [fold_right].
    1: exists nil; split; [ reflexivity | exact I ].
    rewrite E. cbn [dict_step]. eexists; split; [ reflexivity | apply dict_insert_preserve_dict_wf; exact H_wf ].
  Qed.

  Lemma bag_insert_value_comm : forall (b v w : value),
      interp_binop OBagInsert (interp_binop OBagInsert b w) v =
        interp_binop OBagInsert (interp_binop OBagInsert b v) w.
  Proof.
    destruct b; intros; try reflexivity. cbn [interp_binop]. rewrite bag_insert_comm. reflexivity.
  Qed.

  Lemma dict_step_comm : forall attr v w d,
      dict_wf d ->
      dict_step attr v (dict_step attr w (VDict d)) = dict_step attr w (dict_step attr v (VDict d)).
  Proof.
    intros * H_wf. cbn [dict_step]. unfold bucket.
    destruct (value_eqb (row_key attr v) (row_key attr w)) eqn:E.
    1:{ apply value_eqb_eq in E. rewrite <- E.
        rewrite !dict_lookup_insert_same, !dict_insert_insert_same by exact H_wf.
        rewrite bag_insert_value_comm. reflexivity. }
    assert (H_ne : row_key attr v <> row_key attr w)
      by (intro H; rewrite H, value_eqb_refl in E; discriminate).
    rewrite !dict_lookup_insert_diff by congruence.
    rewrite dict_insert_comm by assumption. reflexivity.
  Qed.

  Lemma fold_dict_step_snoc : forall attr l v,
      fold_right (dict_step attr) (VDict nil) (l ++ [v]) = dict_step attr v (fold_right (dict_step attr) (VDict nil) l).
  Proof.
    induction l as [ | w l IH ]; intros v; [ reflexivity | ].
    cbn [app fold_right]. rewrite IH.
    destruct (fold_dict_step_wf attr l) as (d & -> & H_wf).
    apply dict_step_comm; exact H_wf.
  Qed.

  Lemma opt_bag_Permutation : forall vs vs', Permutation vs vs' -> opt_bag vs = opt_bag vs'.
  Proof.
    intros * H. destruct vs as [ | v vs ]; [ apply Permutation_nil in H; subst; reflexivity | ].
    destruct vs' as [ | v' vs' ]; [ apply Permutation_sym, Permutation_nil in H; discriminate | ].
    cbn [opt_bag]. rewrite (Permutation_list_to_bag_eq _ _ H). reflexivity.
  Qed.

  Lemma fold_dict_step_lookup : forall attr l k d,
      fold_right (dict_step attr) (VDict nil) l = VDict d ->
      dict_lookup k d = opt_bag (filter (fun v => value_eqb (row_key attr v) k) l).
  Proof.
    induction l as [ | v l IH ]; cbn [fold_right]; intros k d H.
    1: injection H as <-; reflexivity.
    destruct (fold_dict_step_sorted attr l) as (d0 & E0 & _). rewrite E0 in H.
    cbn [dict_step] in H. injection H as <-. cbn [filter].
    destruct (value_eqb (row_key attr v) k) eqn:E.
    1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same, (fold_dict_step_bucket _ _ _ _ E0).
        reflexivity. }
    1:{ rewrite dict_lookup_insert_diff; [ exact (IH k d0 E0) | ].
        intros ->. rewrite value_eqb_refl in E; discriminate. }
  Qed.

  Lemma bag_remove_bag_insert : forall v (b : list (value * nat)),
      Forall (fun p => 0 < snd p) b -> bag_remove v (bag_insert v b) = b.
  Proof.
    intros v. assert (H_lt : value_ltb v v = false) by (unfold value_ltb; rewrite value_compare_refl; reflexivity).
    induction b as [ | [ v' n ] b IH ]; intros H; cbn [bag_insert].
    1: cbn [bag_remove]; rewrite H_lt, value_eqb_refl; reflexivity.
    inversion H; subst. cbn [snd] in *.
    destruct (value_ltb v v') eqn:E_lt.
    1: cbn [bag_remove]; rewrite H_lt, value_eqb_refl; reflexivity.
    destruct (value_eqb v v') eqn:E_eq.
    1:{ apply value_eqb_eq in E_eq; subst v'. cbn [bag_remove]. rewrite H_lt, value_eqb_refl.
        destruct n; [ lia | reflexivity ]. }
    1: cbn [bag_remove]; rewrite E_lt, E_eq, IH by assumption; reflexivity.
  Qed.

  Lemma dict_remove_step_spec : forall attr v l d,
      dict_wf d ->
      (forall k, dict_lookup k d = opt_bag (filter (fun w => value_eqb (row_key attr w) k) (v :: l))) ->
      exists d', dict_remove_step attr v (VDict d) = VDict d' /\ dict_wf d' /\
                   forall k, dict_lookup k d' = opt_bag (filter (fun w => value_eqb (row_key attr w) k) l).
  Proof.
    intros * H_wf H_lk. unfold dict_remove_step.
    pose proof (H_lk (row_key attr v)) as E. cbn [filter] in E. rewrite value_eqb_refl in E.
    remember (filter (fun w => value_eqb (row_key attr w) (row_key attr v)) l) as F eqn:E_F.
    cbn [opt_bag] in E. rewrite E.
    change (list_to_bag (v :: F)) with (bag_insert v (list_to_bag F)). cbn [interp_binop]. unfold bag_diff.
    change (bag_to_list (bag_insert v nil)) with [v]. cbn [fold_right].
    rewrite bag_remove_bag_insert by apply list_to_bag_pos.
    destruct (value_eqb (VBag (list_to_bag F)) (VBag nil)) eqn:E_nil.
    1:{ apply value_eqb_eq in E_nil. injection E_nil as E_nil. apply list_to_bag_nil in E_nil.
        eexists; split; [ reflexivity | split; [ apply dict_delete_preserve_dict_wf; exact H_wf | ] ].
        intros k. destruct (value_eqb (row_key attr v) k) eqn:E_k.
        1:{ apply value_eqb_eq in E_k; subst k. rewrite dict_lookup_delete_same by exact H_wf.
            rewrite <- E_F, E_nil. reflexivity. }
        1:{ rewrite dict_lookup_delete_diff, H_lk; [ cbn [filter]; rewrite E_k; reflexivity | ].
            intros ->. rewrite value_eqb_refl in E_k; discriminate. } }
    1:{ eexists; split; [ reflexivity | split; [ apply dict_insert_preserve_dict_wf; exact H_wf | ] ].
        intros k. destruct (value_eqb (row_key attr v) k) eqn:E_k.
        1:{ apply value_eqb_eq in E_k; subst k. rewrite dict_lookup_insert_same, <- E_F.
            destruct F; [ | reflexivity ].
            cbn [list_to_bag fold_right] in E_nil. rewrite value_eqb_refl in E_nil; discriminate. }
        1:{ rewrite dict_lookup_insert_diff, H_lk; [ cbn [filter]; rewrite E_k; reflexivity | ].
            intros ->. rewrite value_eqb_refl in E_k; discriminate. } }
  Qed.

  Lemma fold_dict_remove_step : forall attr r l d,
      dict_wf d ->
      (forall k, dict_lookup k d = opt_bag (filter (fun w => value_eqb (row_key attr w) k) (r ++ l))) ->
      exists d', fold_right (dict_remove_step attr) (VDict d) r = VDict d' /\ dict_wf d' /\
                   forall k, dict_lookup k d' = opt_bag (filter (fun w => value_eqb (row_key attr w) k) l).
  Proof.
    induction r as [ | v r IH ]; intros l d H_wf H_lk; cbn [fold_right].
    1: exists d; auto.
    destruct (IH (v :: l) d H_wf) as (d1 & -> & H_wf1 & H_lk1).
    1:{ intros k. rewrite H_lk. apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | ].
        cbn [app]. apply Permutation_middle. }
    apply dict_remove_step_spec; assumption.
  Qed.

  Lemma filter_partition : forall (g : value -> bool) l, Permutation l (filter g l ++ filter (fun v => negb (g v)) l).
  Proof.
    induction l as [ | v l IH ]; cbn [filter]; [ constructor | ].
    destruct (g v); cbn [negb app]; [ apply perm_skip, IH | ].
    eapply perm_trans; [ apply perm_skip, IH | apply Permutation_middle ].
  Qed.

  Lemma fold_dict_remove_filter : forall attr g l,
      fold_right (dict_remove_step attr) (dict_of attr (VList l)) (filter g l)
      = dict_of attr (VList (filter (fun v => negb (g v)) l)).
  Proof.
    intros. cbn [dict_of].
    destruct (fold_dict_step_wf attr l) as (d & E & H_wf). rewrite E.
    destruct (fold_dict_remove_step attr (filter g l) (filter (fun v => negb (g v)) l) d H_wf)
      as (d' & -> & H_wf' & H_lk').
    1:{ intros k. rewrite (fold_dict_step_lookup _ _ _ _ E).
        apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | apply filter_partition ]. }
    destruct (fold_dict_step_wf attr (filter (fun v => negb (g v)) l)) as (d2 & E2 & H_wf2). rewrite E2.
    f_equal. apply dict_wf_lookup_ext; [ exact H_wf' | exact H_wf2 | ].
    intros k. rewrite H_lk', (fold_dict_step_lookup _ _ _ _ E2). reflexivity.
  Qed.

  Lemma interp_dict_remove_body : forall attr tup acc b (store env : locals) v a,
      b <> tup -> b <> acc -> map.get env tup = Some v -> map.get env acc = Some a ->
      interp_expr store env (dict_remove_body attr tup acc b) = dict_remove_step attr v a.
  Proof.
    intros * H_bt H_ba H_tup H_acc. unfold dict_remove_body, dict_remove_step. cbn [interp_expr].
    unfold get_local. rewrite H_tup, H_acc.
    change (match v with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr v).
    destruct a; try reflexivity. cbn [interp_binop].
    destruct (dict_lookup (row_key attr v) l) as [ b0 | ]; [ | reflexivity ].
    rewrite !map.get_put_same, !map.get_put_diff by congruence. rewrite H_tup, H_acc.
    change (match v with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr v).
    cbn [interp_atom interp_binop]. destruct (value_eqb _ _); reflexivity.
  Qed.

  Lemma dict_remove_body_ty : forall (Gstore Genv : tenv) attr tup acc b rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt -> b <> tup -> b <> acc ->
      map.get Genv tup = Some (TRecord rt) -> map.get Genv acc = Some (dict_ty kt rt) ->
      type_of Gstore Genv (dict_remove_body attr tup acc b) (dict_ty kt rt).
  Proof.
    unfold dict_remove_body, dict_ty; intros * H_wf H_a H_bt H_ba H_tup H_acc.
    pose proof (access_record_ty_wf _ _ _ H_wf H_a) as H_kt.
    assert (H_key : forall G, map.get G tup = Some (TRecord rt) -> type_of Gstore G (EAccess (EVar tup) attr) kt)
      by (intros; apply TyEAccess with (tl := rt); [ constructor; assumption | exact H_a ]).
    set (G1 := map.put Genv b (TBag (TRecord rt))).
    assert (H_tup1 : map.get G1 tup = Some (TRecord rt)) by (unfold G1; rewrite map.get_put_diff by congruence; exact H_tup).
    assert (H_acc1 : map.get G1 acc = Some (TDict Unranged kt (TBag (TRecord rt))))
      by (unfold G1; rewrite map.get_put_diff by congruence; exact H_acc).
    apply TyEOptMatch with (t1 := TBag (TRecord rt)).
    1: apply TyEBinop with (t1 := TDict Unranged kt (TBag (TRecord rt))) (t2 := kt);
         [ constructor | constructor; exact H_acc | apply H_key; exact H_tup ].
    1: constructor; exact H_acc.
    apply TyELet with (t1 := TBag (TRecord rt)).
    1:{ apply TyEBinop with (t1 := TBag (TRecord rt)) (t2 := TBag (TRecord rt));
          [ constructor | constructor; apply map.get_put_same | ].
        apply TyEBinop with (t1 := TBag (TRecord rt)) (t2 := TRecord rt);
          [ constructor | constructor; constructor; exact H_wf | constructor; exact H_tup1 ]. }
    fold G1. unfold G1; rewrite Properties.map.put_put_same; fold G1.
    apply TyEIf.
    1: apply TyEBinop with (t1 := TBag (TRecord rt)) (t2 := TBag (TRecord rt));
         [ constructor | constructor; apply map.get_put_same | constructor; constructor; exact H_wf ].
    1: apply TyEBinop with (t1 := TDict Unranged kt (TBag (TRecord rt))) (t2 := kt);
         [ constructor | constructor; exact H_acc1 | apply H_key; exact H_tup1 ].
    1: apply TyETernop with (t1 := TDict Unranged kt (TBag (TRecord rt))) (t2 := kt) (t3 := TBag (TRecord rt));
         [ constructor | constructor; exact H_acc1 | apply H_key; exact H_tup1 | constructor; apply map.get_put_same ].
  Qed.

  Lemma dict_body_ty : forall (Gstore Genv : tenv) attr tup acc b rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      map.get Genv tup = Some (TRecord rt) -> map.get Genv acc = Some (dict_ty kt rt) ->
      type_of Gstore Genv (dict_body attr tup acc b None) (dict_ty kt rt).
  Proof.
    unfold dict_body, dict_ty; intros * H_wf H_a H_tup H_acc.
    assert (H_key : type_of Gstore Genv (EAccess (EVar tup) attr) kt)
      by (apply TyEAccess with (tl := rt); [ constructor; assumption | exact H_a ]).
    apply TyETernop with (t1 := TDict Unranged kt (TBag (TRecord rt))) (t2 := kt) (t3 := TBag (TRecord rt));
      [ constructor | constructor; exact H_acc | exact H_key | ].
    apply TyEBinop with (t1 := TBag (TRecord rt)) (t2 := TRecord rt); [ constructor | | constructor; exact H_tup ].
    apply TyEOptMatch with (t1 := TBag (TRecord rt)).
    1: apply TyEBinop with (t1 := TDict Unranged kt (TBag (TRecord rt))) (t2 := kt);
         [ constructor | constructor; exact H_acc | exact H_key ].
    1: constructor; constructor; exact H_wf.
    1: constructor; apply map.get_put_same.
  Qed.

  Lemma dict_step_spec : forall attr w l d,
      dict_wf d ->
      (forall k, dict_lookup k d = opt_bag (filter (fun v => value_eqb (row_key attr v) k) l)) ->
      exists d', dict_step attr w (VDict d) = VDict d' /\ dict_wf d' /\
                   forall k, dict_lookup k d' = opt_bag (filter (fun v => value_eqb (row_key attr v) k) (w :: l)).
  Proof.
    intros * H_wf H_lk. cbn [dict_step].
    eexists; split; [ reflexivity | split; [ apply dict_insert_preserve_dict_wf; exact H_wf | ] ].
    intros k. cbn [filter]. destruct (value_eqb (row_key attr w) k) eqn:E_k.
    1:{ apply value_eqb_eq in E_k; subst k. rewrite dict_lookup_insert_same. unfold bucket. rewrite H_lk.
        destruct (filter _ l); reflexivity. }
    1:{ rewrite dict_lookup_insert_diff; [ exact (H_lk k) | ].
        intros ->. rewrite value_eqb_refl in E_k; discriminate. }
  Qed.

  Lemma fold_dict_update_step : forall attr (f : value -> value) r l d,
      dict_wf d ->
      (forall k, dict_lookup k d = opt_bag (filter (fun w => value_eqb (row_key attr w) k) (r ++ l))) ->
      exists d', fold_right (fun v a => dict_step attr (f v) (dict_remove_step attr v a)) (VDict d) r = VDict d' /\
                   dict_wf d' /\
                   forall k, dict_lookup k d' = opt_bag (filter (fun w => value_eqb (row_key attr w) k) (List.map f r ++ l)).
  Proof.
    induction r as [ | v r IH ]; intros l d H_wf H_lk; cbn [fold_right].
    1: exists d; auto.
    destruct (IH (v :: l) d H_wf) as (d1 & -> & H_wf1 & H_lk1).
    1:{ intros k. rewrite H_lk. apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | ].
        cbn [app]. apply Permutation_middle. }
    destruct (dict_remove_step_spec attr v (List.map f r ++ l) d1 H_wf1) as (d2 & -> & H_wf2 & H_lk2).
    1:{ intros k. rewrite H_lk1. apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | ].
        apply Permutation_sym, Permutation_middle. }
    apply dict_step_spec; assumption.
  Qed.

  Lemma map_if_partition : forall (g : value -> bool) (f : value -> value) l,
      Permutation (List.map (fun v => if g v then f v else v) l)
        (List.map f (filter g l) ++ filter (fun v => negb (g v)) l).
  Proof.
    induction l as [ | v l IH ]; cbn [List.map filter]; [ constructor | ].
    destruct (g v); cbn [negb List.map app]; [ apply perm_skip, IH | ].
    eapply perm_trans; [ apply perm_skip, IH | apply Permutation_middle ].
  Qed.

  Lemma fold_dict_update_filter : forall attr (g : value -> bool) (f : value -> value) l,
      fold_right (fun v a => dict_step attr (f v) (dict_remove_step attr v a)) (dict_of attr (VList l)) (filter g l)
      = dict_of attr (VList (List.map (fun v => if g v then f v else v) l)).
  Proof.
    intros. cbn [dict_of].
    destruct (fold_dict_step_wf attr l) as (d & E & H_wf). rewrite E.
    destruct (fold_dict_update_step attr f (filter g l) (filter (fun v => negb (g v)) l) d H_wf)
      as (d' & -> & H_wf' & H_lk').
    1:{ intros k. rewrite (fold_dict_step_lookup _ _ _ _ E).
        apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | apply filter_partition ]. }
    destruct (fold_dict_step_wf attr (List.map (fun v => if g v then f v else v) l)) as (d2 & E2 & H_wf2).
    rewrite E2. f_equal. apply dict_wf_lookup_ext; [ exact H_wf' | exact H_wf2 | ].
    intros k. rewrite H_lk', (fold_dict_step_lookup _ _ _ _ E2).
    apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | ].
    apply Permutation_sym, map_if_partition.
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

  Lemma filter_cond_ty : forall (Gstore Genv : tenv) l x p p' t1 t2 t,
      type_of Gstore Genv (flatmap_filter_list l x p x t1 t2) t ->
      (forall tr, type_of Gstore (map.put Genv x tr) p TBool -> type_of Gstore (map.put Genv x tr) p' TBool) ->
      type_of Gstore Genv (flatmap_filter_list l x p' x t1 t2) t.
  Proof.
    intros * H H_p. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    econstructor; [ eassumption | constructor; auto ].
  Qed.

  Lemma dict_aux_correct : forall (Gstore Genv : tenv) ictx attr l aux rt kt,
      Forall (inv_wf Gstore) ictx -> dict_aux ictx attr l = Some aux ->
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt attr = Success kt ->
      type_of Gstore Genv aux (dict_ty kt rt) /\
        forall (store env : locals), holds_all store ictx ->
                                     interp_expr store env aux = dict_of attr (interp_expr store env l).
  Proof.
    intros * H_ictx H_aux H_l H_a.
    apply dict_aux_spec in H_aux as (tbl & id_path & aux_path & h & ti & H_in & H_ti & -> & ->).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (dict_fold_of_ty _ _ _ _ _ _ H_ti H_t) as (rt' & kt' & H_h & H_a' & ->).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
        rewrite H_a in H_a'; inversion H_a'; subst. exact H_aux. }
    1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), (interp_dict_fold_of _ _ _ _ _ H_ti).
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Theorem fold_cons_head_sound : expr_transf_sound (locals := locals) fold_cons_head.
  Proof.
    unfold expr_transf_sound; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct e as [ | | | | | | | | | e1 d x acc body | | | | | | ];
      try (split; [ exact H_e | intros; reflexivity ]).
    destruct e1 as [ | | | | o r l | | | | | | | | | | | ];
      try (split; [ exact H_e | intros; reflexivity ]).
    destruct o; try (split; [ exact H_e | intros; reflexivity ]).
    cbn [fold_cons_head].
    destruct (negb (x =? acc) && negb (free_immut_in acc r)) eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    rewrite Bool.andb_true_iff, !Bool.negb_true_iff, String.eqb_neq in E. destruct E as [ H_ne H_free ].
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (EBinop _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop _ _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ l _ |- _ => rename H into H_l end.
    split.
    1:{ econstructor; [ econstructor; eassumption | ].
        econstructor; [ apply not_free_immut_put_ty2; eassumption | ].
        rewrite Properties.map.put_put_diff by congruence. eassumption. }
    1:{ intros store env H_str H_env. cbn [interp_expr].
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l); inversion H_v; subst.
        cbn [interp_binop fold_right].
        rewrite <- (not_free_immut_put_sem r acc store env _ H_free).
        rewrite Properties.map.put_put_diff by congruence. reflexivity. }
  Qed.

  Theorem dict_snoc_head_sound : expr_transf_sound (locals := locals) dict_snoc_head.
  Proof.
    unfold expr_transf_sound, dict_snoc_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (dict_snoc_of e) as [ [ l r ] | ] eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply dict_snoc_of_spec in E as (t0 & d & x & acc & body & attr & -> & H_attr).
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (EBinop OConcat _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OConcat _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    split.
    1: econstructor; [ econstructor; [ constructor | eassumption | eassumption ] | eassumption | eassumption ].
    intros store env _ _.
    rewrite (interp_dict_fold_of _ _ _ _ _ (dict_fold_of_attr (EBinop OCons r l) _ _ _ _ _ H_attr)).
    rewrite (interp_dict_fold_of _ _ _ _ _ (dict_fold_of_attr _ _ _ _ _ _ H_attr)).
    cbn [interp_expr interp_binop interp_atom].
    destruct (interp_expr store env l); try reflexivity. cbn [dict_of fold_right].
    symmetry. apply fold_dict_step_snoc.
  Qed.

  Theorem dict_delete_head_sound : expr_transf_sound (locals := locals) dict_delete_head.
  Proof.
    unfold expr_transf_sound, dict_delete_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (dict_delete_of e) as [ [ [ attr l ] k ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply dict_delete_of_spec in E as (x & t1 & t2 & E_f & H_free).
    destruct (dict_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p).
    inversion E_tr; subst. inv_tys.
    lazymatch goal with
    | H : access_record ?r attr = Success _, H' : access_record ?r attr = Success _ |- _ =>
        rewrite H in H'; inversion H'; subst
    end.
    split.
    1:{ pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        econstructor; [ constructor | apply dict_fold_ty; eassumption | ].
        eapply not_free_immut_put_ty; eassumption. }
    1:{ intros store env _ _.
        change (interp_expr store env (EBinop ODelete ?a ?b))
          with (interp_binop ODelete (interp_expr store env a) (interp_expr store env b)).
        rewrite (interp_dict_fold_of _ _ _ _ _ (dict_fold_of_dict_fold attr l)), (interp_dict_fold_of _ _ _ _ _ E_f).
        rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key attr v) (interp_expr store env k))).
        2:{ intros v.
            transitivity (interp_unop ONot (interp_expr store (map.put env x v) (EBinop OEq (EAccess (EVar x) attr) k)));
              [ reflexivity | rewrite interp_eq_key by exact H_free; reflexivity ]. }
        destruct (interp_expr store env l); try reflexivity. cbn [dict_of interp_binop].
        rewrite fold_dict_step_delete.
        destruct (fold_dict_step_sorted attr l0) as (d0 & -> & _). reflexivity. }
  Qed.

  Theorem dict_remove_head_sound : expr_transf_sound (locals := locals) dict_remove_head.
  Proof.
    unfold expr_transf_sound, dict_remove_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (dict_remove_of e) as [ [ [ [ [ [ attr l ] x ] p ] t1 ] t2 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply dict_remove_of_spec in E as E_f.
    destruct (dict_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
    pose proof H_F as H_F'. apply filter_ty_inv in H_F' as (tr & E_tr & H_l & H_np).
    injection E_tr as <-.
    inversion H_np; subst.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ p _ |- _ => rename H into H_p end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFold with (t1 := TRecord rt).
        1:{ eapply filter_cond_ty; [ exact H_F | ]. intros tr H. inversion H; subst.
            lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end. assumption. }
        1: apply dict_fold_ty; assumption.
        1: apply dict_remove_body_ty; try assumption; try discriminate.
        1: rewrite map.get_put_diff by discriminate; apply map.get_put_same.
        1: apply map.get_put_same. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        set (g := fun v => match interp_expr store (map.put env x v) p with VBool b => b | _ => false end).
        assert (H_g : forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v)).
        1:{ intros v H_in. unfold g.
            lazymatch goal with H : Forall _ vs |- _ => rewrite Forall_forall in H; specialize (H v H_in) end.
            assert (H_t : type_of_value (interp_expr store (map.put env x v) p) TBool).
            1:{ eapply type_sound; [ exact H_p | exact H_Gs | apply tenv_wf_step; assumption | exact H_str | ].
                apply locals_wf_step; assumption. }
            destruct (interp_expr store (map.put env x v) p); inversion H_t; reflexivity. }
        rewrite (interp_dict_fold_of _ _ _ _ _ E_f).
        rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (g v)) vs E_l).
        2:{ intros v H_in. cbn [interp_expr]. rewrite H_g by exact H_in. reflexivity. }
        rewrite interp_EFold, (interp_filter_list_in _ _ _ _ _ _ _ g vs E_l H_g).
        rewrite (interp_dict_fold_of _ _ _ _ _ (dict_fold_of_dict_fold attr l)), E_l.
        rewrite <- fold_dict_remove_filter. apply fold_right_ext; intros v a.
        apply interp_dict_remove_body; try discriminate.
        1: rewrite map.get_put_diff by discriminate; apply map.get_put_same.
        1: apply map.get_put_same. }
  Qed.

  Lemma interp_dict_update_body : forall attr x new (store env : locals) v a,
      x <> "_tup" -> x <> "_acc" -> free_immut_in "_tup" new = false -> free_immut_in "_acc" new = false ->
      interp_expr store (map.put (map.put env "_tup" v) "_acc" a) (dict_update_body attr x new)
      = dict_step attr (interp_expr store (map.put env x v) new) (dict_remove_step attr v a).
  Proof.
    intros * H_xt H_xa H_ft H_fa. unfold dict_update_body.
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    rewrite (interp_dict_remove_body _ _ _ _ _ _ v a); try discriminate.
    2: rewrite map.get_put_diff by discriminate; apply map.get_put_same.
    2: apply map.get_put_same.
    rewrite Properties.map.put_put_same.
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    cbn [interp_expr]. unfold get_local.
    rewrite map.get_put_diff, map.get_put_same by discriminate.
    rewrite (Properties.map.put_put_diff _ "_acc" x) by congruence.
    rewrite (Properties.map.put_put_diff _ "_tup" x) by congruence.
    rewrite <- (not_free_immut_put_sem new "_acc" store _ _ H_fa), <- (not_free_immut_put_sem new "_tup" store _ _ H_ft).
    apply interp_dict_body; [ apply map.get_put_same | rewrite map.get_put_diff by discriminate; apply map.get_put_same ].
  Qed.

  Theorem dict_update_head_sound : expr_transf_sound (locals := locals) dict_update_head.
  Proof.
    unfold expr_transf_sound, dict_update_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (dict_update_of e) as [ [ [ [ [ [ attr l ] x ] p ] new ] t0 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply dict_update_of_spec in E as (E_f & H_xt & H_xa & H_ft & H_fa).
    destruct (dict_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
    inversion H_F; subst.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar x) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ x _) x = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    lazymatch goal with H : type_of _ _ l _ |- _ => rename H into H_l end.
    lazymatch goal with H : type_of _ _ p _ |- _ => rename H into H_p end.
    lazymatch goal with H : type_of _ _ new _ |- _ => rename H into H_new end.
    lazymatch goal with H : type_of _ _ (EAtom (ANil t0)) _ |- _ => rename H into H_nil end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFold with (t1 := TRecord rt).
        1:{ apply TyEFlatmap_List with (t1 := TRecord rt); [ exact H_l | ].
            apply TyEIf; [ exact H_p | | exact H_nil ].
            apply TyEBinop with (t1 := TRecord rt) (t2 := TList (TRecord rt));
              [ constructor | constructor; apply map.get_put_same | exact H_nil ]. }
        1: apply dict_fold_ty; assumption.
        unfold dict_update_body. set (G2 := map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (dict_ty kt rt)).
        assert (H_tup2 : map.get G2 "_tup" = Some (TRecord rt))
          by (unfold G2; rewrite map.get_put_diff by discriminate; apply map.get_put_same).
        apply TyELet with (t1 := dict_ty kt rt).
        1: apply dict_remove_body_ty; try assumption; try discriminate; apply map.get_put_same.
        unfold G2 at 1; rewrite Properties.map.put_put_same; fold G2.
        apply TyELet with (t1 := TRecord rt).
        1:{ apply TyELet with (t1 := TRecord rt); [ constructor; exact H_tup2 | ].
            unfold G2. rewrite (Properties.map.put_put_diff _ "_acc" x) by congruence.
            rewrite (Properties.map.put_put_diff _ "_tup" x) by congruence.
            apply not_free_immut_put_ty2; [ exact H_fa | ]. apply not_free_immut_put_ty2; [ exact H_ft | ].
            exact H_new. }
        apply dict_body_ty; try assumption; [ apply map.get_put_same | ].
        rewrite map.get_put_diff by discriminate. unfold G2. apply map.get_put_same. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        set (g := fun v => match interp_expr store (map.put env x v) p with VBool b => b | _ => false end).
        assert (H_g : forall v, In v vs -> interp_expr store (map.put env x v) p = VBool (g v)).
        1:{ intros v H_in. unfold g.
            lazymatch goal with H : Forall _ vs |- _ => rewrite Forall_forall in H; specialize (H v H_in) end.
            assert (H_t : type_of_value (interp_expr store (map.put env x v) p) TBool).
            1:{ eapply type_sound; [ exact H_p | exact H_Gs | apply tenv_wf_step; assumption | exact H_str | ].
                apply locals_wf_step; assumption. }
            destruct (interp_expr store (map.put env x v) p); inversion H_t; reflexivity. }
        rewrite (interp_dict_fold_of _ _ _ _ _ E_f), (interp_map_if_in _ _ _ _ _ _ _ g vs E_l H_g).
        rewrite interp_EFold, (interp_filter_list_in _ _ _ _ _ _ _ g vs E_l H_g).
        rewrite (interp_dict_fold_of _ _ _ _ _ (dict_fold_of_dict_fold attr l)), E_l.
        rewrite <- (fold_dict_update_filter attr g (fun v => interp_expr store (map.put env x v) new)).
        apply fold_right_ext; intros v a. apply interp_dict_update_body; assumption. }
  Qed.

  Theorem eq_filter_to_lookup_sound : expr_transf_sound (locals := locals) eq_filter_to_lookup.
  Proof.
    unfold expr_transf_sound, eq_filter_to_lookup; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (eq_filter_of e) as [ [ [ attr l ] k ] | ] eqn:E_lk;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (eq_filter_ty_inv _ _ _ _ _ _ _ E_lk H_e) as (rt & kt & -> & H_l & H_a & H_k).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ pose proof (dict_fold_ty Gstore Genv attr l rt kt ltac:(assumption) H_a H_l) as H_d.
        unfold dict_ty in H_d.
        econstructor; [ econstructor; [ constructor | exact H_d | exact H_k ] | | ].
        1: constructor; constructor; assumption.
        1: constructor; apply map.get_put_same. }
    1:{ intros store env _ _. rewrite (interp_eq_filter _ _ _ _ store env E_lk).
        cbn [interp_expr]. rewrite (interp_dict_fold_of _ _ _ _ _ (dict_fold_of_dict_fold attr l)).
        destruct (interp_expr store env l); try reflexivity. cbn [dict_of].
        destruct (fold_dict_step_sorted attr l0) as (d0 & E0 & _). rewrite E0. cbn [interp_binop].
        rewrite <- (fold_dict_step_bucket _ _ _ _ E0). unfold bucket.
        destruct (dict_lookup _ d0); [ | reflexivity ].
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition dict_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if has_dict_for ictx e then eq_filter_to_lookup e else e.

  Theorem dict_lookup_rule_sound : ictx_rule_sound (locals := locals) dict_lookup_rule.
  Proof.
    apply (gated_rule_sound (fun ictx _ e => has_dict_for ictx e)). exact eq_filter_to_lookup_sound.
  Qed.

  Definition dict_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := dict_read_head ictx.

  Theorem dict_read_rule_sound : ictx_rule_sound (locals := locals) dict_read_rule.
  Proof.
    unfold ictx_rule_sound, preserve_ty, preserve_sem, dict_read_rule, dict_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (dict_fold_of e) as [ [ attr l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (dict_aux ictx attr l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        destruct (dict_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_l & H_a & ->).
        eapply dict_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (dict_fold_of e) as [ [ attr l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (dict_aux ictx attr l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        destruct (dict_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_l & H_a & ->).
        eapply dict_aux_correct in E_aux as [ _ H_aux ]; [ | eassumption .. ].
        rewrite H_aux by exact H_h. symmetry. apply interp_dict_fold_of; exact E_f. }
  Qed.
End WithMap.
