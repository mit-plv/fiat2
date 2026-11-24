Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.index.IndexInterface fiat2.index.IndexUtils fiat2.FlatmapForms
  fiat2.constraint.KeyCheck.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A unique index on one attribute, from each key to a row with that key.  It
   is defined on any table, the row nearest the head winning a shared key; the
   rules that read rows back out of it rely on a key on the attribute. *)

Definition uniq_body (attr tup acc : string) : expr :=
  ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar tup).

Definition uniq_fold (attr : string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (uniq_body attr "_tup" "_acc").

Definition uniq_ty (kt : type) (rt : list (string * type)) : type :=
  TDict Unranged kt (TRecord rt).

Definition uniq_idx_ty (attr : string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => uniq_ty (get_attr_type rt attr) rt
  | _ => TUnit
  end.

Definition uniq_idx (attr : string) : IndexInterface.index :=
  IndexInterface.mk "_h" (uniq_fold attr (EVar "_h")) (uniq_idx_ty attr) (tbl_has_attr attr).

(* The attribute and the rows of an index built from scratch, with any binder names *)
Definition uniq_fold_of (e : expr) : option (string * expr) :=
  match e with
  | EFold l (EAtom (AEmptyDict Unranged _)) tup acc
      (ETernop OInsert (EVar acc1) (EAccess (EVar tup1) attr) (EVar tup2)) =>
      if negb (String.eqb tup acc) && String.eqb acc acc1 && String.eqb tup tup1 && String.eqb tup tup2
      then Some (attr, l) else None
  | _ => None
  end.

(* The attribute and the rows of a key, from the condition it puts on each row *)
Definition key_of_inv (i : invariant) : option (string * expr) :=
  match i with
  | ConstraintInv tbl path row
      (EBinop OEq
         (EUnop OLength
            (flatmap_filter_list l r2 (EBinop OEq (EAccess (EVar r2') attr) (EAccess (EVar row') attr')) r2'' _ _))
         (EAtom (AInt n))) =>
      if expr_eqb l (access_path (ELoc tbl) path) && negb (String.eqb row r2) && String.eqb r2 r2'
         && String.eqb r2 r2'' && String.eqb row row' && String.eqb attr attr' && Z.eqb n 1
      then Some (attr, l) else None
  | _ => None
  end.

Definition has_key (ictx : list invariant) (attr : string) (l : expr) : bool :=
  existsb (fun i => match key_of_inv i with
                    | Some (attr', l') => String.eqb attr attr' && expr_eqb l l'
                    | None => false
                    end) ictx.

Definition uniq_aux_of (attr : string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match uniq_fold_of ti with
      | Some (attr', EVar h') =>
          if String.eqb attr attr' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored unique index of the rows l on attr, if the context has one *)
Fixpoint uniq_aux (ictx : list invariant) (attr : string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match uniq_aux_of attr l i with
                 | Some aux => Some aux
                 | None => uniq_aux ictx attr l
                 end
  end.

Definition uniq_read_head (ictx : list invariant) (e : expr) : expr :=
  match uniq_fold_of e with
  | Some (attr, l) => match uniq_aux ictx attr l with
                      | Some aux => aux
                      | None => e
                      end
  | None => e
  end.

(* The index's attribute, and the attribute, rows and key of the rows removed *)
Definition uniq_delete_of (e : expr) : option (string * string * expr * expr) :=
  match uniq_fold_of e with
  | Some (attr, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x1) attr') k)) x2 _ _) =>
      if String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k) then Some (attr, attr', l, k) else None
  | _ => None
  end.

Definition uniq_delete_head (e : expr) : expr :=
  match uniq_delete_of e with
  | Some (attr, attr', l, k) => if String.eqb attr attr' then EBinop ODelete (uniq_fold attr l) k else e
  | None => e
  end.

(* The one row with key k on attr' is the one removed, and the only one with its key on attr *)
Definition uniq_cross_delete_head (e : expr) : expr :=
  match uniq_delete_of e with
  | Some (attr, attr', l, k) =>
      EOptMatch (EBinop OLookup (uniq_fold attr' l) k) (uniq_fold attr l) "_r"
        (EBinop ODelete (uniq_fold attr l) (EAccess (EVar "_r") attr))
  | None => e
  end.

Definition cross_delete_ok (ictx : list invariant) (e : expr) : bool :=
  match uniq_delete_of e with
  | Some (attr, attr', l, _) => has_key ictx attr l && has_key ictx attr' l && negb (free_immut_in "_r" l)
  | None => false
  end.

(* An equality filter on rows as a bag or as a list, the latter having at most
   one row under a key, so in no particular order *)
Definition lookup_key_of (e : expr) : option (string * expr * expr) :=
  match eq_filter_of e with
  | Some r => Some r
  | None => eq_filter_list_of e
  end.

Definition uniq_lookup_head (e : expr) : expr :=
  match eq_filter_of e with
  | Some (attr, l, k) =>
      EOptMatch (EBinop OLookup (uniq_fold attr l) k) (EAtom (AEmptyBag None)) "_r"
        (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r"))
  | None =>
      match eq_filter_list_of e with
      | Some (attr, l, k) =>
          EOptMatch (EBinop OLookup (uniq_fold attr l) k) (EAtom (ANil None)) "_r"
            (EBinop OCons (EVar "_r") (EAtom (ANil None)))
      | None => e
      end
  end.

Definition lookup_ok (ictx : list invariant) (e : expr) : bool :=
  match lookup_key_of e with
  | Some (attr, l, _) => has_key ictx attr l && match uniq_aux ictx attr l with
                                                 | Some _ => true
                                                 | None => false
                                                 end
  | None => false
  end.

(* The key a row written to x has, from a key on the rows at a path of x *)
Definition post_key_of (x : string) (e : expr) (i : invariant) : option (string * expr) :=
  match i with
  | ConstraintInv tbl path _ _ =>
      if String.eqb tbl x then
        match key_of_inv i, field_at e path with
        | Some (attr, _), Some u => Some (attr, u)
        | _, _ => None
        end
      else None
  | _ => None
  end.

(* The keys the rows written by x := e have once the context holds after the write *)
Definition post_keys (ictx : list invariant) (x : string) (e : expr) : list (string * expr) :=
  flat_map (fun i => match post_key_of x e i with
                     | Some p => [p]
                     | None => nil
                     end) ictx.

Definition has_post_key (keys : list (string * expr)) (attr : string) (u : expr) : bool :=
  existsb (fun '(attr', u') => String.eqb attr attr' && expr_eqb u u') keys.

(* An index of rows updated by key, the key being on ka before the update and
   on the index's attribute after it *)
Definition uniq_update_of (ictx : list invariant) (keys : list (string * expr)) (e : expr)
  : option (string * expr * string * string * expr * expr) :=
  match uniq_fold_of e with
  | Some (attr, u) =>
      match update_of u with
      | Some (l, x, ka, k, new) =>
          if has_key ictx ka l && has_post_key keys attr u && negb (String.eqb x "_r")
             && negb (free_immut_in "_r" l) && negb (free_immut_in "_r" k) && negb (free_immut_in "_r" new)
          then Some (attr, l, x, ka, k, new) else None
      | None => None
      end
  | None => None
  end.

(* The index of the updated row inserted into the rows without it *)
Definition delete_insert (attr : string) (l : expr) (x ka : string) (k new : expr) : expr :=
  EOptMatch (EBinop OLookup (uniq_fold ka l) k) (uniq_fold attr l) "_r"
    (uniq_fold attr
       (EBinop OCons (ELet (EVar "_r") x new)
          (flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x) ka) k)) x None None))).

Definition uniq_update_head (ictx : list invariant) (keys : list (string * expr)) (e : expr) : expr :=
  match uniq_update_of ictx keys e with
  | Some (attr, l, x, ka, k, new) => delete_insert attr l x ka k new
  | None => e
  end.

Fixpoint uniq_entries (attr : string) (rows : list value) : list (value * value) :=
  match rows with
  | nil => nil
  | v :: rows => dict_insert (row_key attr v) v (uniq_entries attr rows)
  end.

Definition uniq_of (attr : string) (v : value) : value :=
  match v with
  | VList rows => VDict (uniq_entries attr rows)
  | _ => VUnit
  end.

Lemma uniq_fold_of_spec : forall e attr l,
    uniq_fold_of e = Some (attr, l) ->
    exists a tup acc,
      e = EFold l (EAtom (AEmptyDict Unranged a)) tup acc (uniq_body attr tup acc) /\ tup <> acc.
Proof.
  unfold uniq_fold_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-. split_conds.
  do 3 eexists; split; [ reflexivity | assumption ].
Qed.

Lemma uniq_fold_of_uniq_fold : forall attr l, uniq_fold_of (uniq_fold attr l) = Some (attr, l).
Proof.
  intros. reflexivity.
Qed.

Lemma key_of_inv_spec : forall i attr l,
    key_of_inv i = Some (attr, l) ->
    exists tbl path row r2 t1 t2,
      i = ConstraintInv tbl path row
            (EBinop OEq
               (EUnop OLength
                  (flatmap_filter_list l r2 (EBinop OEq (EAccess (EVar r2) attr) (EAccess (EVar row) attr)) r2 t1 t2))
               (EAtom (AInt 1))) /\
        l = access_path (ELoc tbl) path /\ row <> r2.
Proof.
  unfold key_of_inv; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-. split_conds.
  lazymatch goal with H : Z.eqb _ 1 = true |- _ => apply Z.eqb_eq in H; subst end.
  do 6 eexists; split; [ reflexivity | auto ].
Qed.

Lemma has_key_spec : forall ictx attr l,
    has_key ictx attr l = true -> exists i, In i ictx /\ key_of_inv i = Some (attr, l).
Proof.
  unfold has_key; intros * H. apply existsb_exists in H as (i & H_in & H).
  destruct (key_of_inv i) as [ [ attr' l' ] | ] eqn:E; try discriminate.
  split_conds. eauto.
Qed.

Lemma uniq_aux_spec : forall ictx attr l aux,
    uniq_aux ictx attr l = Some aux ->
    exists tbl id_path aux_path h ti,
      In (IndexInv tbl id_path aux_path h ti) ictx /\ uniq_fold_of ti = Some (attr, EVar h) /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [uniq_aux]; intros * H; [ discriminate | ].
  destruct (uniq_aux_of attr l i) eqn:E.
  1:{ injection H as <-. unfold uniq_aux_of in E.
      repeat (destruct_match_hyp; try discriminate).
      injection E as <-. split_conds.
      do 5 eexists; split; [ left; reflexivity | ]. eauto. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & ti & H_in & H_rest).
      do 5 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Lemma uniq_delete_of_spec : forall e attr attr' l k,
    uniq_delete_of e = Some (attr, attr', l, k) ->
    exists x t1 t2,
      uniq_fold_of e = Some (attr, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x) attr') k)) x t1 t2)
      /\ free_immut_in x k = false.
Proof.
  unfold uniq_delete_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <-. split_conds. eauto.
Qed.

Lemma uniq_entries_sorted : forall attr rows,
    StronglySorted (fun p p' => is_true (dict_entry_leb p p')) (uniq_entries attr rows).
Proof.
  induction rows; cbn [uniq_entries]; [ constructor | apply dict_insert_preserve_SSorted; assumption ].
Qed.

Lemma uniq_entries_delete : forall attr k rows,
    uniq_entries attr (filter (fun v => negb (value_eqb (row_key attr v) k)) rows)
    = dict_delete k (uniq_entries attr rows).
Proof.
  induction rows as [ | v rows IH ]; cbn [filter uniq_entries]; [ reflexivity | ].
  destruct (value_eqb (row_key attr v) k) eqn:E; cbn [negb uniq_entries].
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_delete_insert_same by apply uniq_entries_sorted.
      exact IH. }
  1:{ rewrite IH, dict_delete_insert_diff; [ reflexivity | | apply uniq_entries_sorted ].
      intros ->. rewrite value_eqb_refl in E; discriminate. }
Qed.

Lemma uniq_lookup_None : forall attr k rows,
    dict_lookup k (uniq_entries attr rows) = None -> forall v, In v rows -> row_key attr v <> k.
Proof.
  induction rows as [ | v0 rows IH ]; cbn [uniq_entries In]; intros H v H_in; [ contradiction | ].
  destruct (value_eqb (row_key attr v0) k) eqn:E.
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same in H; discriminate. }
  assert (H_ne : k <> row_key attr v0) by (intros ->; rewrite value_eqb_refl in E; discriminate).
  rewrite dict_lookup_insert_diff in H by exact H_ne.
  destruct H_in as [ <- | H_in ]; [ congruence | exact (IH H v H_in) ].
Qed.

Lemma uniq_lookup_Some : forall attr k rows r,
    dict_lookup k (uniq_entries attr rows) = Some r -> In r rows /\ row_key attr r = k.
Proof.
  induction rows as [ | v0 rows IH ]; cbn [uniq_entries In]; intros r H; [ discriminate | ].
  destruct (value_eqb (row_key attr v0) k) eqn:E.
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same in H.
      injection H as <-. auto. }
  assert (H_ne : k <> row_key attr v0) by (intros ->; rewrite value_eqb_refl in E; discriminate).
  rewrite dict_lookup_insert_diff in H by exact H_ne.
  apply IH in H as [ ? ? ]. auto.
Qed.

Lemma uniq_lookup_filter : forall attr k rows,
    NoDup (List.map (row_key attr) rows) ->
    filter (fun v => value_eqb (row_key attr v) k) rows =
      match dict_lookup k (uniq_entries attr rows) with
      | Some r => [r]
      | None => nil
      end.
Proof.
  induction rows as [ | v rows IH ]; cbn [filter uniq_entries List.map]; intros H_nd; [ reflexivity | ].
  inversion H_nd as [ | ? ? H_nin H_nd' ]; subst.
  destruct (value_eqb (row_key attr v) k) eqn:E.
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same, IH by exact H_nd'.
      destruct (dict_lookup (row_key attr v) (uniq_entries attr rows)) eqn:E'; [ | reflexivity ].
      apply uniq_lookup_Some in E' as [ H_in E_k ].
      exfalso; apply H_nin. rewrite <- E_k. apply in_map; exact H_in. }
  1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E; discriminate).
      apply IH; exact H_nd'. }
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

(* With keys on both attributes, removing the rows with key k on attr' removes
   the rows with r's key on attr, for the row r with key k on attr' *)
Lemma filter_other_key : forall attr attr' k rows r,
    NoDup (List.map (row_key attr) rows) -> NoDup (List.map (row_key attr') rows) ->
    In r rows -> row_key attr' r = k ->
    filter (fun v => negb (value_eqb (row_key attr' v) k)) rows =
      filter (fun v => negb (value_eqb (row_key attr v) (row_key attr r))) rows.
Proof.
  intros * H_nd H_nd' H_r E_k. apply filter_ext_in. intros v H_v.
  destruct (value_eqb (row_key attr' v) k) eqn:E1, (value_eqb (row_key attr v) (row_key attr r)) eqn:E2;
    try reflexivity; exfalso.
  1:{ apply value_eqb_eq in E1. subst k.
      rewrite (NoDup_map_inj _ _ _ _ _ _ H_nd' H_v H_r E1), value_eqb_refl in E2. discriminate. }
  1:{ apply value_eqb_eq in E2.
      rewrite (NoDup_map_inj _ _ _ _ _ _ H_nd H_v H_r E2), E_k, value_eqb_refl in E1. discriminate. }
Qed.

Lemma uniq_update_of_spec : forall ictx keys e attr l x ka k new,
    uniq_update_of ictx keys e = Some (attr, l, x, ka, k, new) ->
    exists u, uniq_fold_of e = Some (attr, u) /\ update_of u = Some (l, x, ka, k, new) /\
                has_key ictx ka l = true /\ has_post_key keys attr u = true /\ x <> "_r" /\
                free_immut_in "_r" l = false /\ free_immut_in "_r" k = false /\ free_immut_in "_r" new = false.
Proof.
  unfold uniq_update_of; intros * H.
  destruct (uniq_fold_of e) as [ [ attr' u ] | ]; [ | discriminate ].
  destruct (update_of u) as [ [ [ [ [ l' x' ] ka' ] k' ] new' ] | ] eqn:E; [ | discriminate ].
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <- <-. split_conds. eexists; intuition eauto.
Qed.

Lemma uniq_entries_wf : forall attr rows, dict_wf (uniq_entries attr rows).
Proof.
  induction rows; cbn [uniq_entries dict_wf]; [ exact I | apply dict_insert_preserve_dict_wf; assumption ].
Qed.

(* A unique index does not see the order of rows with distinct keys *)
Lemma uniq_entries_perm : forall attr xs ys,
    NoDup (List.map (row_key attr) xs) -> Permutation xs ys -> uniq_entries attr xs = uniq_entries attr ys.
Proof.
  intros * H_nd H_p. induction H_p as [ | v xs ys H_p IH | v w xs | xs ys zs H_p1 IH1 H_p2 IH2 ];
    cbn [uniq_entries List.map] in *.
  1: reflexivity.
  1: inversion H_nd; subst; rewrite IH; auto.
  1:{ inversion H_nd as [ | ? ? H_nin H_nd' ]; subst. apply dict_insert_comm; [ | apply uniq_entries_wf ].
      intro E. apply H_nin. rewrite E. left; reflexivity. }
  1:{ rewrite IH1 by assumption. apply IH2.
      eapply Permutation_NoDup; [ apply Permutation_map; exact H_p1 | exact H_nd ]. }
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

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma uniq_fold_ty : forall (Gstore Genv : tenv) attr l rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      type_of Gstore Genv l (TList (TRecord rt)) ->
      type_of Gstore Genv (uniq_fold attr l) (uniq_ty kt rt).
  Proof.
    unfold uniq_fold, uniq_body, uniq_ty; intros * H_wf H_a H_l.
    pose proof (access_record_ty_wf _ _ _ H_wf H_a) as H_kt.
    assert (H_tup : map.get (map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (TDict Unranged kt (TRecord rt))) "_tup"
                    = Some (TRecord rt))
      by (rewrite map.get_put_diff by discriminate; apply map.get_put_same).
    econstructor; [ exact H_l | constructor; constructor; assumption | ].
    econstructor; [ constructor | constructor; apply map.get_put_same | | constructor; exact H_tup ].
    econstructor; [ constructor; exact H_tup | exact H_a ].
  Qed.

  #[global] Instance uniq_idx_ok (attr : string) : ok (uniq_idx attr).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty uniq_idx].
    intros t H_wf H_is. unfold tbl_has_attr in H_is.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    rewrite inb_true_iff in H_is. apply In_access_record in H_is as [ kt H_a ].
    inversion H_wf; subst. cbn [uniq_idx_ty].
    replace (get_attr_type rt attr) with kt by (unfold get_attr_type; rewrite H_a; reflexivity).
    apply uniq_fold_ty; auto. constructor. apply map.get_put_same.
  Qed.

  Lemma uniq_fold_of_ty : forall (Gstore Genv : tenv) e attr l t,
      uniq_fold_of e = Some (attr, l) -> type_of Gstore Genv e t ->
      exists rt kt, type_of Gstore Genv l (TList (TRecord rt)) /\ access_record rt attr = Success kt /\
                      t = uniq_ty kt rt.
  Proof.
    intros * H_e H_t. apply uniq_fold_of_spec in H_e as (a & tup & acc & -> & H_ne).
    inversion H_t; subst. unfold uniq_body in *. inv_tys.
    all: do 2 eexists; split; [ eassumption | split; [ eassumption | reflexivity ] ].
  Qed.

  Lemma interp_uniq_fold_of : forall e attr l (store env : locals),
      uniq_fold_of e = Some (attr, l) ->
      interp_expr store env e = uniq_of attr (interp_expr store env l).
  Proof.
    intros * H. apply uniq_fold_of_spec in H as (a & tup & acc & -> & H_ne).
    rewrite interp_EFold. destruct (interp_expr store env l); try reflexivity. cbn [uniq_of].
    induction l0 as [ | v rows IH ]; cbn [fold_right uniq_entries]; [ reflexivity | ].
    rewrite IH. unfold uniq_body. cbn [interp_expr interp_ternop]. unfold get_local.
    rewrite map.get_put_same, map.get_put_diff, map.get_put_same by congruence. reflexivity.
  Qed.

  Lemma interp_row_key : forall (store env : locals) x attr v,
      map.get env x = Some v -> interp_expr store env (EAccess (EVar x) attr) = row_key attr v.
  Proof.
    intros * H. cbn [interp_expr]. unfold get_local. rewrite H. reflexivity.
  Qed.

  Lemma key_of_inv_sound : forall ictx i attr l (store env : locals),
      In i ictx -> key_of_inv i = Some (attr, l) -> holds_all store ictx ->
      exists rows, interp_expr store env l = VList rows /\ NoDup (List.map (row_key attr) rows).
  Proof.
    intros * H_in H_i H_h.
    apply key_of_inv_spec in H_i as (tbl & path & row & r2 & t1 & t2 & -> & -> & H_ne).
    unfold holds_all in H_h. rewrite Forall_forall in H_h. specialize (H_h _ H_in). cbn [inv_holds] in H_h.
    destruct (map.get store tbl) as [ v | ] eqn:E; [ | contradiction ].
    destruct (value_at v path) as [ [] | ] eqn:E_p; try contradiction.
    assert (E_l : forall env', interp_expr store env' (access_path (ELoc tbl) path) = VList l).
    { intros. apply interp_access_path. cbn [interp_expr]. unfold get_local. rewrite E. exact E_p. }
    exists l. split; [ apply E_l | ].
    apply (Forall_count_one_iff_NoDup _ _ value_eqb (row_key attr) l value_eqb_true_iff).
    rewrite Forall_forall in *. intros r H_r. specialize (H_h r H_r).
    rewrite interp_EBinop, interp_EUnop in H_h.
    rewrite interp_filter_list with (g := fun v => value_eqb (row_key attr v) (row_key attr r)) in H_h.
    2:{ intros w. rewrite interp_eq_key by (cbn; apply String.eqb_neq; congruence).
        rewrite interp_row_key with (v := r) by apply map.get_put_same. reflexivity. }
    rewrite E_l in H_h. cbn [interp_unop interp_binop interp_atom] in H_h.
    injection H_h as H_h. apply value_eqb_true_iff in H_h. injection H_h as H_h. lia.
  Qed.

  Lemma has_key_sound : forall ictx attr l (store env : locals),
      has_key ictx attr l = true -> holds_all store ictx ->
      exists rows, interp_expr store env l = VList rows /\ NoDup (List.map (row_key attr) rows).
  Proof.
    intros * H_k H_h. apply has_key_spec in H_k as (i & H_in & H_i).
    eapply key_of_inv_sound; eassumption.
  Qed.

  Lemma uniq_aux_correct : forall (Gstore Genv : tenv) ictx attr l aux rt kt,
      Forall (inv_wf Gstore) ictx -> uniq_aux ictx attr l = Some aux ->
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt attr = Success kt ->
      type_of Gstore Genv aux (uniq_ty kt rt) /\
        forall (store env : locals), holds_all store ictx ->
                                     interp_expr store env aux = uniq_of attr (interp_expr store env l).
  Proof.
    intros * H_ictx H_aux H_l H_a.
    apply uniq_aux_spec in H_aux as (tbl & id_path & aux_path & h & ti & H_in & H_ti & -> & ->).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (uniq_fold_of_ty _ _ _ _ _ _ H_ti H_t) as (rt' & kt' & H_h & H_a' & ->).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
        rewrite H_a in H_a'; inversion H_a'; subst. exact H_aux. }
    1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), (interp_uniq_fold_of _ _ _ _ _ H_ti).
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition uniq_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := uniq_read_head ictx.

  Theorem uniq_read_rule_sound : ictx_rule_sound (locals := locals) uniq_read_rule.
  Proof.
    unfold ictx_rule_sound, preserve_ty, preserve_sem, uniq_read_rule, uniq_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (uniq_fold_of e) as [ [ attr l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (uniq_aux ictx attr l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_l & H_a & ->).
        eapply uniq_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (uniq_fold_of e) as [ [ attr l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (uniq_aux ictx attr l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_l & H_a & ->).
        eapply uniq_aux_correct in E_aux as [ _ H_aux ]; [ | eassumption .. ].
        rewrite H_aux by exact H_h. symmetry. apply interp_uniq_fold_of; exact E_f. }
  Qed.

  (* The typing and meaning of an index of the rows removed by key k on attr' *)
  Lemma uniq_delete_of_ty : forall (Gstore Genv : tenv) e attr attr' l k t,
      tenv_wf Gstore -> tenv_wf Genv ->
      uniq_delete_of e = Some (attr, attr', l, k) -> type_of Gstore Genv e t ->
      exists rt kt kt', t = uniq_ty kt rt /\ type_wf (TRecord rt) /\ type_of Gstore Genv l (TList (TRecord rt)) /\
                          access_record rt attr = Success kt /\ access_record rt attr' = Success kt' /\
                          type_of Gstore Genv k kt'.
  Proof.
    intros * H_Gs H_Ge E H_e. apply uniq_delete_of_spec in E as (x & t1 & t2 & E_f & H_free).
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p).
    inversion E_tr; subst.
    lazymatch goal with H : type_of _ _ (EUnop ONot _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    destruct (key_cond_ty_inv _ _ _ _ _ _ ltac:(eassumption) H_free) as (rt' & kt' & E_rt & H_a' & H_k).
    injection E_rt as ->.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    eauto 10.
  Qed.

  Lemma interp_uniq_delete_of : forall e attr attr' l k (store env : locals),
      uniq_delete_of e = Some (attr, attr', l, k) ->
      interp_expr store env e =
        match interp_expr store env l with
        | VList rows =>
            VDict (uniq_entries attr
                     (filter (fun v => negb (value_eqb (row_key attr' v) (interp_expr store env k))) rows))
        | _ => VUnit
        end.
  Proof.
    intros * E. apply uniq_delete_of_spec in E as (x & t1 & t2 & E_f & H_free).
    rewrite (interp_uniq_fold_of _ _ _ _ _ E_f).
    rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key attr' v) (interp_expr store env k))).
    2:{ intros v.
        transitivity (interp_unop ONot (interp_expr store (map.put env x v) (EBinop OEq (EAccess (EVar x) attr') k)));
          [ reflexivity | rewrite interp_eq_key by exact H_free; reflexivity ]. }
    destruct (interp_expr store env l); reflexivity.
  Qed.

  Theorem uniq_delete_head_sound : expr_transf_sound (locals := locals) uniq_delete_head.
  Proof.
    unfold expr_transf_sound, uniq_delete_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (uniq_delete_of e) as [ [ [ [ attr attr' ] l ] k ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (String.eqb attr attr') eqn:E_a; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply String.eqb_eq in E_a; subst attr'.
    destruct (uniq_delete_of_ty _ _ _ _ _ _ _ _ H_Gs H_Ge E H_e)
      as (rt & kt & kt' & -> & H_wf & H_l & H_a & H_a' & H_k).
    rewrite H_a in H_a'; injection H_a' as <-.
    split.
    1: econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_k ].
    1:{ intros store env _ _. rewrite (interp_uniq_delete_of _ _ _ _ _ _ _ E).
        cbn [interp_expr]. rewrite (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold attr l)).
        destruct (interp_expr store env l); try reflexivity. cbn [uniq_of interp_binop].
        rewrite uniq_entries_delete. reflexivity. }
  Qed.

  Definition uniq_cross_delete_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if cross_delete_ok ictx e then uniq_cross_delete_head e else e.

  Theorem uniq_cross_delete_rule_sound : ictx_rule_sound (locals := locals) uniq_cross_delete_rule.
  Proof.
    apply (ictx_gated_rule_sound (fun ictx _ => cross_delete_ok ictx)).
    unfold cross_delete_ok, uniq_cross_delete_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (uniq_delete_of e) as [ [ [ [ attr attr' ] l ] k ] | ] eqn:E; [ | discriminate ].
    apply Bool.andb_true_iff in H_ok as [ H_ok H_free ]. apply Bool.andb_true_iff in H_ok as [ H_key H_key' ].
    apply Bool.negb_true_iff in H_free.
    destruct (uniq_delete_of_ty _ _ _ _ _ _ _ _ H_Gs H_Ge E H_e)
      as (rt & kt & kt' & -> & H_wf & H_l & H_a & H_a' & H_k).
    split.
    1:{ econstructor.
        1: econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_k ].
        1: apply uniq_fold_ty; eassumption.
        econstructor; [ constructor | apply uniq_fold_ty; [ eassumption | eassumption | ] | ].
        1: apply not_free_immut_put_ty2; assumption.
        econstructor; [ constructor; apply map.get_put_same | exact H_a ]. }
    1:{ intros store env H_h _ _.
        destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_nd).
        destruct (has_key_sound _ _ _ store env H_key' H_h) as (rows' & E_l' & H_nd').
        rewrite E_l in E_l'. injection E_l' as <-.
        rewrite (interp_uniq_delete_of _ _ _ _ _ _ _ E), E_l.
        change (interp_expr store env (EOptMatch ?e ?e_none ?x ?e_some))
          with (match interp_expr store env e with
                | VOption None => interp_expr store env e_none
                | VOption (Some v) => interp_expr store (map.put env x v) e_some
                | _ => VUnit
                end).
        change (interp_expr store env (EBinop OLookup ?a ?b))
          with (interp_binop OLookup (interp_expr store env a) (interp_expr store env b)).
        rewrite (interp_uniq_fold_of (uniq_fold attr' l) attr' l), (interp_uniq_fold_of (uniq_fold attr l) attr l) by apply uniq_fold_of_uniq_fold.
        rewrite E_l. cbn [uniq_of interp_binop].
        destruct (dict_lookup (interp_expr store env k) (uniq_entries attr' rows)) as [ r | ] eqn:E_r.
        1:{ change (interp_expr ?s ?en (EBinop ODelete ?a ?b))
              with (interp_binop ODelete (interp_expr s en a) (interp_expr s en b)).
            rewrite (interp_uniq_fold_of (uniq_fold attr l) attr l) by apply uniq_fold_of_uniq_fold.
            rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_free), E_l. cbn [uniq_of interp_binop].
            rewrite interp_row_key with (v := r) by apply map.get_put_same.
            apply uniq_lookup_Some in E_r as [ H_r E_k ].
            rewrite (filter_other_key _ _ _ _ _ H_nd H_nd' H_r E_k), uniq_entries_delete. reflexivity. }
        1:{ rewrite filter_all; [ reflexivity | ]. intros v H_v.
            rewrite (proj2 (Bool.negb_true_iff _)); [ reflexivity | ].
            apply Bool.not_true_iff_false. intros E_v. apply value_eqb_eq in E_v.
            exact (uniq_lookup_None _ _ _ E_r v H_v E_v). } }
  Qed.

  Definition uniq_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if lookup_ok ictx e then uniq_lookup_head e else e.

  Theorem uniq_lookup_rule_sound : ictx_rule_sound (locals := locals) uniq_lookup_rule.
  Proof.
    apply (ictx_gated_rule_sound (fun ictx _ => lookup_ok ictx)).
    unfold lookup_ok, lookup_key_of, uniq_lookup_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (eq_filter_of e) as [ [ [ attr l ] k ] | ] eqn:E_lk.
    1:{ apply Bool.andb_true_iff in H_ok as [ H_key _ ].
        destruct (eq_filter_ty_inv _ _ _ _ _ _ _ E_lk H_e) as (rt & kt & -> & H_l & H_a & H_k).
        pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        split.
        1:{ econstructor; [ econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_k ] | | ].
            1: constructor; constructor; assumption.
            econstructor; [ constructor | constructor; constructor; assumption | constructor; apply map.get_put_same ]. }
        1:{ intros store env H_h _ _.
            destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_nd).
            rewrite (interp_eq_filter _ _ _ _ store env E_lk), E_l.
            cbn [interp_expr]. rewrite (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold attr l)), E_l.
            cbn [uniq_of interp_binop]. rewrite uniq_lookup_filter by exact H_nd.
            destruct (dict_lookup _ _); [ | reflexivity ].
            cbn [interp_expr interp_atom interp_binop]. unfold get_local. rewrite map.get_put_same. reflexivity. } }
    destruct (eq_filter_list_of e) as [ [ [ attr l ] k ] | ] eqn:E_lk'; [ | discriminate ].
    apply Bool.andb_true_iff in H_ok as [ H_key _ ].
    destruct (eq_filter_list_ty_inv _ _ _ _ _ _ _ E_lk' H_e) as (rt & kt & -> & H_l & H_a & H_k).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ econstructor; [ econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_k ] | | ].
        1: constructor; constructor; assumption.
        econstructor; [ constructor | constructor; apply map.get_put_same | constructor; constructor; assumption ]. }
    1:{ intros store env H_h _ _.
        destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_nd).
        rewrite (interp_eq_filter_list _ _ _ _ store env E_lk'), E_l.
        cbn [interp_expr]. rewrite (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold attr l)), E_l.
        cbn [uniq_of interp_binop]. rewrite uniq_lookup_filter by exact H_nd.
        destruct (dict_lookup _ _); [ | reflexivity ].
        cbn [interp_expr interp_atom interp_binop]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.
  Lemma post_keys_sound : forall ictx x e attr u (Gstore Genv : tenv) t (store env : locals),
      type_of Gstore Genv e t -> has_post_key (post_keys ictx x e) attr u = true ->
      holds_all (map.put store x (interp_expr store env e)) ictx ->
      exists rows, interp_expr store env u = VList rows /\ NoDup (List.map (row_key attr) rows).
  Proof.
    intros * H_e H_k H_h.
    unfold has_post_key in H_k. apply existsb_exists in H_k as ([ attr' u' ] & H_in & H_eq).
    apply Bool.andb_true_iff in H_eq as [ E1 E2 ]. apply String.eqb_eq in E1. apply expr_eqb_true in E2.
    subst attr' u'.
    unfold post_keys in H_in. apply in_flat_map in H_in as (i & H_i & H_in).
    destruct (post_key_of x e i) as [ [ a v ] | ] eqn:E_i; [ | destruct H_in ].
    destruct H_in as [ E | [] ]. injection E as -> ->.
    unfold post_key_of in E_i. destruct i as [ tbl path row cond | ]; try discriminate.
    destruct (String.eqb tbl x) eqn:E_x; try discriminate. apply String.eqb_eq in E_x; subst tbl.
    destruct (key_of_inv (ConstraintInv x path row cond)) as [ [ attr0 l0 ] | ] eqn:E_k; try discriminate.
    destruct (field_at e path) as [ u0 | ] eqn:E_f; try discriminate.
    injection E_i as <- <-.
    pose proof E_k as E_k'.
    apply key_of_inv_spec in E_k' as (tbl & path' & row' & r2 & t1 & t2 & E_inv & -> & _).
    injection E_inv as <- <- _ _.
    destruct (key_of_inv_sound _ _ _ _ _ env H_i E_k H_h) as (rows & E_rows & H_nd).
    exists rows. split; [ | exact H_nd ].
    rewrite <- E_rows. symmetry. apply interp_access_path.
    cbn [interp_expr]. unfold get_local. rewrite map.get_put_same.
    eapply field_at_sound; eassumption.
  Qed.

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
    lazymatch goal with Hb : Some _ = Some _ |- _ => injection Hb as -> end.
    lazymatch goal with
    | Hc : type_of _ _ (EBinop OEq _ _) TBool |- _ =>
        destruct (key_cond_ty_inv _ _ _ _ _ _ Hc H_free) as (rt & kt & -> & H_a & H_k)
    end.
    eauto 8.
  Qed.

  Lemma delete_insert_ty : forall (Gstore Genv : tenv) attr l x ka k new rt kt kat,
      tenv_wf Gstore -> tenv_wf Genv -> type_wf (TRecord rt) ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore (map.put Genv x (TRecord rt)) new (TRecord rt) ->
      access_record rt attr = Success kt -> access_record rt ka = Success kat -> type_of Gstore Genv k kat ->
      x <> "_r" -> free_immut_in "_r" l = false -> free_immut_in "_r" k = false ->
      free_immut_in "_r" new = false -> free_immut_in x k = false ->
      type_of Gstore Genv (delete_insert attr l x ka k new) (uniq_ty kt rt).
  Proof.
    intros * H_Gs H_Ge H_wf H_l H_new H_a H_ka H_k H_x H_rl H_rk H_rn H_xk. unfold delete_insert.
    econstructor.
    1: econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_k ].
    1: apply uniq_fold_ty; eassumption.
    apply uniq_fold_ty; [ assumption | assumption | ].
    econstructor; [ constructor | | ].
    1:{ econstructor; [ constructor; apply map.get_put_same | ].
        rewrite Properties.map.put_put_diff by congruence.
        apply not_free_immut_put_ty2; assumption. }
    apply TyEFlatmap_List with (t1 := TRecord rt).
    1: apply not_free_immut_put_ty2; assumption.
    apply TyEIf.
    1:{ econstructor; [ constructor | ].
        econstructor; [ constructor | | ].
        1: econstructor; [ constructor; apply map.get_put_same | exact H_ka ].
        apply not_free_immut_put_ty2; [ assumption | apply not_free_immut_put_ty2; assumption ]. }
    1: econstructor; [ constructor | constructor; apply map.get_put_same | constructor; constructor; assumption ].
    1: constructor; constructor; assumption.
  Qed.

  Lemma uniq_update_head_ty : forall ictx keys (Gstore Genv : tenv) e t,
      tenv_wf Gstore -> tenv_wf Genv -> type_of Gstore Genv e t ->
      type_of Gstore Genv (uniq_update_head ictx keys e) t.
  Proof.
    unfold uniq_update_head; intros * H_Gs H_Ge H_e.
    destruct (uniq_update_of ictx keys e) as [ [ [ [ [ [ attr l ] x ] ka ] k ] new ] | ] eqn:E; [ | exact H_e ].
    apply uniq_update_of_spec in E as (u & E_f & E_u & _ & _ & H_x & H_rl & H_rk & H_rn).
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_u & H_a & ->).
    destruct (update_of_ty _ _ _ _ _ _ _ _ _ E_u H_u) as (rt' & kat & E_t & H_l & H_new & H_ka & H_k).
    injection E_t as <-.
    pose proof (update_of_spec _ _ _ _ _ _ E_u) as (? & _ & H_xk).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    eapply delete_insert_ty; eassumption.
  Qed.

  Lemma uniq_update_head_sem : forall ictx keys (store env : locals) e,
      holds_all store ictx ->
      (forall attr u, has_post_key keys attr u = true ->
                      exists rows, interp_expr store env u = VList rows /\ NoDup (List.map (row_key attr) rows)) ->
      interp_expr store env (uniq_update_head ictx keys e) = interp_expr store env e.
  Proof.
    unfold uniq_update_head; intros * H_h H_keys.
    destruct (uniq_update_of ictx keys e) as [ [ [ [ [ [ attr l ] x ] ka ] k ] new ] | ] eqn:E; [ | reflexivity ].
    apply uniq_update_of_spec in E as (u & E_f & E_u & H_ka & H_post & H_x & H_rl & H_rk & H_rn).
    pose proof (update_of_spec _ _ _ _ _ _ E_u) as (? & _ & H_xk).
    destruct (has_key_sound _ _ _ store env H_ka H_h) as (rows & E_l & H_nd).
    destruct (H_keys _ _ H_post) as (urows & E_ur & H_nd').
    rewrite (interp_uniq_fold_of _ _ _ _ _ E_f), E_ur.
    rewrite (interp_update_of _ _ _ _ _ _ store env E_u), E_l in E_ur. injection E_ur as E_ur. subst urows.
    set (K := interp_expr store env k) in *.
    set (g := fun v => interp_expr store (map.put env x v) new) in *.
    unfold delete_insert.
    change (interp_expr store env (EOptMatch ?a ?b ?y ?c))
      with (match interp_expr store env a with
            | VOption None => interp_expr store env b
            | VOption (Some v) => interp_expr store (map.put env y v) c
            | _ => VUnit
            end).
    change (interp_expr store env (EBinop OLookup ?a ?b))
      with (interp_binop OLookup (interp_expr store env a) (interp_expr store env b)).
    rewrite (interp_uniq_fold_of (uniq_fold ka l) ka l), (interp_uniq_fold_of (uniq_fold attr l) attr l)
      by apply uniq_fold_of_uniq_fold.
    rewrite E_l. cbn [uniq_of interp_binop]. fold K.
    destruct (dict_lookup K (uniq_entries ka rows)) as [ r | ] eqn:E_r.
    1:{ apply uniq_lookup_Some in E_r as [ H_r E_k ].
        rewrite (interp_uniq_fold_of _ attr _) by apply uniq_fold_of_uniq_fold.
        change (interp_expr ?s ?en (EBinop OCons ?a ?b))
          with (interp_binop OCons (interp_expr s en a) (interp_expr s en b)).
        change (interp_expr ?s ?en (ELet ?a ?y ?b)) with (interp_expr s (map.put en y (interp_expr s en a)) b).
        change (interp_expr ?s ?en (EVar ?y)) with (get_local en y). unfold get_local. rewrite map.get_put_same.
        rewrite Properties.map.put_put_diff by congruence.
        rewrite <- (not_free_immut_put_sem new "_r" store (map.put env x r) r H_rn).
        rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key ka v) K)).
        2:{ intros v. change (interp_expr ?s ?en (EUnop ONot ?a)) with (interp_unop ONot (interp_expr s en a)).
            rewrite interp_eq_key by exact H_xk. rewrite <- (not_free_immut_put_sem k "_r" store env r H_rk).
            reflexivity. }
        rewrite <- (not_free_immut_put_sem l "_r" store env r H_rl), E_l. cbn [uniq_of interp_binop]. fold (g r).
        f_equal. symmetry.
        change (dict_insert (row_key attr (g r)) (g r) (uniq_entries attr (filter (fun v => negb (value_eqb (row_key ka v) K)) rows)))
          with (uniq_entries attr (g r :: filter (fun v => negb (value_eqb (row_key ka v) K)) rows)).
        apply uniq_entries_perm; [ exact H_nd' | ].
        exact (update_perm ka K g rows r H_nd H_r E_k). }
    1:{ rewrite update_no_match; [ reflexivity | ]. intros v H_v E_v. exact (uniq_lookup_None _ _ _ E_r v H_v E_v). }
  Qed.

  Definition uniq_update_rule (ictx : list invariant) (x : string) (e : expr) : expr :=
    map_fields (uniq_update_head ictx (post_keys ictx x e)) e.

  Theorem uniq_update_rule_sound : assign_rule_sound (locals := locals) uniq_update_rule.
  Proof.
    unfold assign_rule_sound, uniq_update_rule; intros * H_Gs H_Ge H_ictx H_x H_e. split.
    1:{ eapply map_fields_ty; [ | exact H_e ]. intros; apply uniq_update_head_ty; assumption. }
    1:{ intros store env H_store H_env H_h H_post. eapply map_fields_sem; [ | exact H_e ].
        intros e' t' _. apply uniq_update_head_sem; [ exact H_h | ].
        intros attr u H_k. eapply post_keys_sound; eassumption. }
  Qed.
End WithMap.
