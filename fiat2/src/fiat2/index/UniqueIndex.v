Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.index.IndexInterface fiat2.index.IndexUtils fiat2.FlatmapForms
  fiat2.KeyForms fiat2.constraint.KeyCheck.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A unique index on a key of one attribute or several, from each key to a row
   with that key.  It is defined on any table, the row nearest the head winning
   a shared key; the rules that read rows back out of it rely on a key
   constraint on those attributes. *)

Definition uniq_body (ks : list string) (tup acc : string) : expr :=
  ETernop OInsert (EVar acc) (key_at ks (EVar tup)) (EVar tup).

Definition uniq_fold (ks : list string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (uniq_body ks "_tup" "_acc").

Definition uniq_ty (kt : type) (rt : list (string * type)) : type :=
  TDict Unranged kt (TRecord rt).

Definition uniq_idx_ty (ks : list string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => uniq_ty (key_ty rt ks) rt
  | _ => TUnit
  end.

Definition tbl_has_key (ks : list string) (t : type) : bool :=
  match ks with
  | nil => false
  | _ => names_nodup ks && forallb (fun a => tbl_has_attr a t) ks
  end.

Definition uniq_idx (ks : list string) : IndexInterface.index :=
  IndexInterface.mk "_h" (uniq_fold ks (EVar "_h")) (uniq_idx_ty ks) (tbl_has_key ks).

(* The key and the rows of an index built from scratch, with any binder names *)
Definition uniq_fold_of (e : expr) : option (list string * expr) :=
  match e with
  | EFold l (EAtom (AEmptyDict Unranged _)) tup acc (ETernop OInsert (EVar acc1) kx (EVar tup2)) =>
      if negb (String.eqb tup acc) && String.eqb acc acc1 && String.eqb tup tup2
      then option_map (fun ks => (ks, l)) (key_at_of tup kx) else None
  | _ => None
  end.

(* The attributes a conjunction of equalities is on, in order *)
Fixpoint conj_attrs (p : expr) : list string :=
  match p with
  | EBinop OAnd (EBinop OEq (EAccess _ a) _) rest => a :: conj_attrs rest
  | EBinop OEq (EAccess _ a) _ => [a]
  | _ => nil
  end.

(* The key and the rows of a key constraint, from the condition it puts on each row *)
Definition key_of_inv (i : invariant) : option (list string * expr) :=
  match i with
  | ConstraintInv tbl path row
      (EBinop OEq (EUnop OLength (flatmap_filter_list l r2 p r2' _ _)) (EAtom (AInt n))) =>
      let ks := conj_attrs p in
      if expr_eqb l (access_path (ELoc tbl) path) && negb (String.eqb row r2) && String.eqb r2 r2'
         && expr_eqb p (eq_on_attrs ks (EVar r2) (EVar row)) && names_nodup ks && negb (names_eqb ks nil)
         && Z.eqb n 1
      then Some (ks, l) else None
  | _ => None
  end.

Definition has_key (ictx : list invariant) (ks : list string) (l : expr) : bool :=
  existsb (fun i => match key_of_inv i with
                    | Some (ks', l') => names_eqb ks ks' && expr_eqb l l'
                    | None => false
                    end) ictx.

Definition uniq_aux_of (ks : list string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match uniq_fold_of ti with
      | Some (ks', EVar h') =>
          if names_eqb ks ks' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored unique index of the rows l on ks, if the context has one *)
Fixpoint uniq_aux (ictx : list invariant) (ks : list string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match uniq_aux_of ks l i with
                 | Some aux => Some aux
                 | None => uniq_aux ictx ks l
                 end
  end.

Definition uniq_read_head (ictx : list invariant) (e : expr) : expr :=
  match uniq_fold_of e with
  | Some (ks, l) => match uniq_aux ictx ks l with
                    | Some aux => aux
                    | None => e
                    end
  | None => e
  end.

(* x's key on ks equals k, which does not read x *)
Definition key_eq_of (x : string) (p : expr) : option (list string * expr) :=
  match p with
  | EBinop OEq kx k =>
      match key_at_of x kx with
      | Some ks => if negb (free_immut_in x k) then Some (ks, k) else None
      | None => None
      end
  | _ => None
  end.

(* The index's key, and the key, rows and key value of the rows removed *)
Definition uniq_delete_of (e : expr) : option (list string * list string * expr * expr) :=
  match uniq_fold_of e with
  | Some (ks, flatmap_filter_list l x (EUnop ONot p) x2 _ _) =>
      if String.eqb x x2 then option_map (fun '(ks', k) => (ks, ks', l, k)) (key_eq_of x p) else None
  | _ => None
  end.

Definition uniq_delete_head (e : expr) : expr :=
  match uniq_delete_of e with
  | Some (ks, ks', l, k) => if names_eqb ks ks' then EBinop ODelete (uniq_fold ks l) k else e
  | None => e
  end.

(* The one row with key k on ks' is the one removed, and the only one with its key on ks *)
Definition uniq_cross_delete_head (e : expr) : expr :=
  match uniq_delete_of e with
  | Some (ks, ks', l, k) =>
      EOptMatch (EBinop OLookup (uniq_fold ks' l) k) (uniq_fold ks l) "_r"
        (EBinop ODelete (uniq_fold ks l) (key_at ks (EVar "_r")))
  | None => e
  end.

Definition cross_delete_ok (ictx : list invariant) (e : expr) : bool :=
  match uniq_delete_of e with
  | Some (ks, ks', l, _) => has_key ictx ks l && has_key ictx ks' l && negb (free_immut_in "_r" l)
  | None => false
  end.

(* A key filter on rows as a bag or as a list, the latter having at most one
   row under a key, so in no particular order *)
Definition key_filter_of (e : expr) : option (list string * expr * expr) :=
  match e with
  | flatmap_filter_bag (EUnop OBagOfList l) x p x' _ _ =>
      if String.eqb x x' then option_map (fun '(ks, k) => (ks, l, k)) (key_eq_of x p) else None
  | _ => None
  end.

Definition key_filter_list_of (e : expr) : option (list string * expr * expr) :=
  match e with
  | flatmap_filter_list l x p x' _ _ =>
      if String.eqb x x' then option_map (fun '(ks, k) => (ks, l, k)) (key_eq_of x p) else None
  | _ => None
  end.

Definition lookup_key_of (e : expr) : option (list string * expr * expr) :=
  match key_filter_of e with
  | Some r => Some r
  | None => key_filter_list_of e
  end.

Definition uniq_lookup_head (e : expr) : expr :=
  match key_filter_of e with
  | Some (ks, l, k) =>
      EOptMatch (EBinop OLookup (uniq_fold ks l) k) (EAtom (AEmptyBag None)) "_r"
        (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_r"))
  | None =>
      match key_filter_list_of e with
      | Some (ks, l, k) =>
          EOptMatch (EBinop OLookup (uniq_fold ks l) k) (EAtom (ANil None)) "_r"
            (EBinop OCons (EVar "_r") (EAtom (ANil None)))
      | None => e
      end
  end.

Definition lookup_ok (ictx : list invariant) (e : expr) : bool :=
  match lookup_key_of e with
  | Some (ks, l, _) => has_key ictx ks l && match uniq_aux ictx ks l with
                                           | Some _ => true
                                           | None => false
                                           end
  | None => false
  end.

(* Whether a stored unique index can probe the rows of l satisfying p *)
Definition uniq_serves (ictx : list invariant) (l : expr) (x : string) (p : expr) : bool :=
  lookup_ok ictx (flatmap_filter_bag (EUnop OBagOfList l) x p x None None).

(* The key a row written to x has, from a key on the rows at a path of x *)
Definition post_key_of (x : string) (e : expr) (i : invariant) : option (list string * expr) :=
  match i with
  | ConstraintInv tbl path _ _ =>
      if String.eqb tbl x then
        match key_of_inv i, field_at e path with
        | Some (ks, _), Some u => Some (ks, u)
        | _, _ => None
        end
      else None
  | _ => None
  end.

(* The keys the rows written by x := e have once the context holds after the write *)
Definition post_keys (ictx : list invariant) (x : string) (e : expr) : list (list string * expr) :=
  flat_map (fun i => match post_key_of x e i with
                     | Some p => [p]
                     | None => nil
                     end) ictx.

Definition has_post_key (keys : list (list string * expr)) (ks : list string) (u : expr) : bool :=
  existsb (fun '(ks', u') => names_eqb ks ks' && expr_eqb u u') keys.

(* An index of rows updated by key, the key being on ka before the update and
   on the index's key after it *)
Definition uniq_update_of (ictx : list invariant) (keys : list (list string * expr)) (e : expr)
  : option (list string * expr * string * string * expr * expr) :=
  match uniq_fold_of e with
  | Some (ks, u) =>
      match update_of u with
      | Some (l, x, ka, k, new) =>
          if has_key ictx [ka] l && has_post_key keys ks u && negb (String.eqb x "_r")
             && negb (free_immut_in "_r" l) && negb (free_immut_in "_r" k) && negb (free_immut_in "_r" new)
          then Some (ks, l, x, ka, k, new) else None
      | None => None
      end
  | None => None
  end.

(* The index of the updated row inserted into the rows without it *)
Definition delete_insert (ks : list string) (l : expr) (x ka : string) (k new : expr) : expr :=
  EOptMatch (EBinop OLookup (uniq_fold [ka] l) k) (uniq_fold ks l) "_r"
    (uniq_fold ks
       (EBinop OCons (ELet (EVar "_r") x new)
          (flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x) ka) k)) x None None))).

Definition uniq_update_head (ictx : list invariant) (keys : list (list string * expr)) (e : expr) : expr :=
  match uniq_update_of ictx keys e with
  | Some (ks, l, x, ka, k, new) => delete_insert ks l x ka k new
  | None => e
  end.

Definition uniq_remove_body (ks : list string) : expr :=
  EBinop ODelete (EVar "_acc") (key_at ks (EVar "_tup")).

Definition uniq_insert_body (ks : list string) (x : string) (new : expr) : expr :=
  ELet (ELet (EVar "_tup") x new) "_tup" (uniq_body ks "_tup" "_acc").

(* An index of rows updated on any condition, with a key on the index's key
   before and after the update *)
Definition uniq_update_where_of (ictx : list invariant) (keys : list (list string * expr)) (e : expr)
  : option (list string * expr * string * expr * expr * option type) :=
  match uniq_fold_of e with
  | Some (ks, u) =>
      match map_if_of u with
      | Some (l, x, p, new, t) =>
          if has_key ictx ks l && has_post_key keys ks u then Some (ks, l, x, p, new, t) else None
      | None => None
      end
  | None => None
  end.

(* The rows the update changes all taken out of the index, then their new versions put in *)
Definition uniq_update_where_head (served : expr -> string -> expr -> bool) (ictx : list invariant)
  (keys : list (list string * expr)) (e : expr) : expr :=
  match uniq_update_where_of ictx keys e with
  | Some (ks, l, x, p, new, t) =>
      EFold (rows_where served l x p t t)
        (EFold (rows_where served l x p t t) (uniq_fold ks l) "_tup" "_acc" (uniq_remove_body ks))
        "_tup" "_acc" (uniq_insert_body ks x new)
  | None => e
  end.

Definition uniq_delete_where_of (e : expr) : option (list string * expr * string * expr * option type * option type) :=
  match uniq_fold_of e with
  | Some (ks, flatmap_filter_list l x (EUnop ONot p) x' t1 t2) =>
      if String.eqb x x' then Some (ks, l, x, p, t1, t2) else None
  | _ => None
  end.

(* The rows a delete on any condition drops all taken out of the index by their keys *)
Definition uniq_delete_where_head (served : expr -> string -> expr -> bool) (e : expr) : expr :=
  match uniq_delete_where_of e with
  | Some (ks, l, x, p, t1, t2) => EFold (rows_where served l x p t1 t2) (uniq_fold ks l) "_tup" "_acc" (uniq_remove_body ks)
  | None => e
  end.

Definition delete_where_ok (ictx : list invariant) (e : expr) : bool :=
  match uniq_delete_where_of e with
  | Some (ks, l, _, _, _, _) => has_key ictx ks l
  | None => false
  end.

Fixpoint uniq_entries (ks : list string) (rows : list value) : list (value * value) :=
  match rows with
  | nil => nil
  | v :: rows => dict_insert (row_key_on ks v) v (uniq_entries ks rows)
  end.

Definition uniq_of (ks : list string) (v : value) : value :=
  match v with
  | VList rows => VDict (uniq_entries ks rows)
  | _ => VUnit
  end.

Lemma uniq_fold_of_spec : forall e ks l,
    uniq_fold_of e = Some (ks, l) ->
    exists a tup acc,
      e = EFold l (EAtom (AEmptyDict Unranged a)) tup acc (uniq_body ks tup acc) /\ tup <> acc /\
        NoDup ks /\ ks <> nil.
Proof.
  unfold uniq_fold_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  destruct (key_at_of _ _) as [ ks' | ] eqn:E_k; [ | discriminate ].
  apply key_at_of_spec in E_k as (-> & ? & ?).
  cbn [option_map] in H. injection H as <- <-. split_conds.
  do 3 eexists; split; [ reflexivity | auto ].
Qed.

Lemma uniq_fold_of_uniq_fold : forall ks l, NoDup ks -> ks <> nil -> uniq_fold_of (uniq_fold ks l) = Some (ks, l).
Proof.
  intros * H_nd H_ne. unfold uniq_fold, uniq_body. cbn [uniq_fold_of]. rewrite key_at_of_key_at by assumption.
  reflexivity.
Qed.

Lemma conj_attrs_eq_on_attrs : forall ks e1 e2, conj_attrs (eq_on_attrs ks e1 e2) = ks.
Proof.
  induction ks as [ | a [ | b ks ] IH ]; intros; [ reflexivity | reflexivity | ].
  change (eq_on_attrs (a :: b :: ks) e1 e2) with (EBinop OAnd (EBinop OEq (EAccess e1 a) (EAccess e2 a)) (eq_on_attrs (b :: ks) e1 e2)).
  cbn [conj_attrs]. rewrite IH. reflexivity.
Qed.

Lemma key_of_inv_spec : forall i ks l,
    key_of_inv i = Some (ks, l) ->
    exists tbl path row r2 t1 t2,
      i = ConstraintInv tbl path row
            (EBinop OEq
               (EUnop OLength (flatmap_filter_list l r2 (eq_on_attrs ks (EVar r2) (EVar row)) r2 t1 t2))
               (EAtom (AInt 1))) /\
        l = access_path (ELoc tbl) path /\ row <> r2 /\ NoDup ks /\ ks <> nil.
Proof.
  unfold key_of_inv; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-. split_conds.
  lazymatch goal with H : Z.eqb _ 1 = true |- _ => apply Z.eqb_eq in H; subst end.
  lazymatch goal with H : names_nodup _ = true |- _ => apply names_nodup_NoDup in H end.
  lazymatch goal with H : names_eqb _ nil = false |- _ => rename H into E_ne end.
  lazymatch goal with E : ?p = eq_on_attrs (conj_attrs ?p) _ _ |- _ =>
    set (ks := conj_attrs p) in *; clearbody ks; subst p end.
  do 6 eexists; split; [ reflexivity | ].
  repeat split; auto. intros E. rewrite E in E_ne. discriminate.
Qed.

Lemma has_key_spec : forall ictx ks l,
    has_key ictx ks l = true -> exists i, In i ictx /\ key_of_inv i = Some (ks, l).
Proof.
  unfold has_key; intros * H. apply existsb_exists in H as (i & H_in & H).
  destruct (key_of_inv i) as [ [ ks' l' ] | ] eqn:E; try discriminate.
  apply Bool.andb_true_iff in H as [ H1 H2 ]. apply names_eqb_eq in H1. apply expr_eqb_true in H2. subst. eauto.
Qed.

Lemma uniq_aux_spec : forall ictx ks l aux,
    uniq_aux ictx ks l = Some aux ->
    exists tbl id_path aux_path h ti,
      In (IndexInv tbl id_path aux_path h ti) ictx /\ uniq_fold_of ti = Some (ks, EVar h) /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [uniq_aux]; intros * H; [ discriminate | ].
  destruct (uniq_aux_of ks l i) eqn:E.
  1:{ injection H as <-. unfold uniq_aux_of in E.
      repeat (destruct_match_hyp; try discriminate).
      injection E as <-. split_conds.
      lazymatch goal with H : names_eqb _ _ = true |- _ => apply names_eqb_eq in H; subst end.
      do 5 eexists; split; [ left; reflexivity | ]. eauto. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & ti & H_in & H_rest).
      do 5 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Lemma key_eq_of_spec : forall x p ks k,
    key_eq_of x p = Some (ks, k) ->
    p = EBinop OEq (key_at ks (EVar x)) k /\ free_immut_in x k = false /\ NoDup ks /\ ks <> nil.
Proof.
  unfold key_eq_of; intros * H.
  repeat (destruct_match_hyp; try discriminate). injection H as <- <-.
  lazymatch goal with H : key_at_of _ _ = Some _ |- _ => apply key_at_of_spec in H as (-> & ? & ?) end.
  split_conds. auto.
Qed.

Lemma uniq_delete_of_spec : forall e ks ks' l k,
    uniq_delete_of e = Some (ks, ks', l, k) ->
    exists x t1 t2,
      uniq_fold_of e = Some (ks, flatmap_filter_list l x (EUnop ONot (EBinop OEq (key_at ks' (EVar x)) k)) x t1 t2)
      /\ free_immut_in x k = false /\ NoDup ks' /\ ks' <> nil.
Proof.
  unfold uniq_delete_of; intros * H.
  destruct (uniq_fold_of e) as [ [ ks0 u ] | ] eqn:E; [ | discriminate ].
  repeat (destruct_match_hyp; try discriminate).
  destruct (key_eq_of _ _) as [ [ ks1 k1 ] | ] eqn:E_k; [ | discriminate ].
  cbn [option_map] in H. injection H as <- <- <- <-. split_conds.
  apply key_eq_of_spec in E_k as (-> & ? & ? & ?). eauto 7.
Qed.

Lemma uniq_entries_sorted : forall ks rows,
    StronglySorted (fun p p' => is_true (dict_entry_leb p p')) (uniq_entries ks rows).
Proof.
  induction rows; cbn [uniq_entries]; [ constructor | apply dict_insert_preserve_SSorted; assumption ].
Qed.

Lemma uniq_entries_delete : forall ks k rows,
    uniq_entries ks (filter (fun v => negb (value_eqb (row_key_on ks v) k)) rows)
    = dict_delete k (uniq_entries ks rows).
Proof.
  induction rows as [ | v rows IH ]; cbn [filter uniq_entries]; [ reflexivity | ].
  destruct (value_eqb (row_key_on ks v) k) eqn:E; cbn [negb uniq_entries].
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_delete_insert_same by apply uniq_entries_sorted.
      exact IH. }
  1:{ rewrite IH, dict_delete_insert_diff; [ reflexivity | | apply uniq_entries_sorted ].
      intros ->. rewrite value_eqb_refl in E; discriminate. }
Qed.

Lemma uniq_lookup_None : forall ks k rows,
    dict_lookup k (uniq_entries ks rows) = None -> forall v, In v rows -> row_key_on ks v <> k.
Proof.
  induction rows as [ | v0 rows IH ]; cbn [uniq_entries In]; intros H v H_in; [ contradiction | ].
  destruct (value_eqb (row_key_on ks v0) k) eqn:E.
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same in H; discriminate. }
  assert (H_ne : k <> row_key_on ks v0) by (intros ->; rewrite value_eqb_refl in E; discriminate).
  rewrite dict_lookup_insert_diff in H by exact H_ne.
  destruct H_in as [ <- | H_in ]; [ congruence | exact (IH H v H_in) ].
Qed.

Lemma uniq_lookup_Some : forall ks k rows r,
    dict_lookup k (uniq_entries ks rows) = Some r -> In r rows /\ row_key_on ks r = k.
Proof.
  induction rows as [ | v0 rows IH ]; cbn [uniq_entries In]; intros r H; [ discriminate | ].
  destruct (value_eqb (row_key_on ks v0) k) eqn:E.
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same in H.
      injection H as <-. auto. }
  assert (H_ne : k <> row_key_on ks v0) by (intros ->; rewrite value_eqb_refl in E; discriminate).
  rewrite dict_lookup_insert_diff in H by exact H_ne.
  apply IH in H as [ ? ? ]. auto.
Qed.

Lemma uniq_lookup_filter : forall ks k rows,
    NoDup (List.map (row_key_on ks) rows) ->
    filter (fun v => value_eqb (row_key_on ks v) k) rows =
      match dict_lookup k (uniq_entries ks rows) with
      | Some r => [r]
      | None => nil
      end.
Proof.
  induction rows as [ | v rows IH ]; cbn [filter uniq_entries List.map]; intros H_nd; [ reflexivity | ].
  inversion H_nd as [ | ? ? H_nin H_nd' ]; subst.
  destruct (value_eqb (row_key_on ks v) k) eqn:E.
  1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same, IH by exact H_nd'.
      destruct (dict_lookup (row_key_on ks v) (uniq_entries ks rows)) eqn:E'; [ | reflexivity ].
      apply uniq_lookup_Some in E' as [ H_in E_k ].
      exfalso; apply H_nin. rewrite <- E_k. apply in_map; exact H_in. }
  1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E; discriminate).
      apply IH; exact H_nd'. }
Qed.

(* With keys on both ks and ks', removing the rows with key k on ks' removes
   the rows with r's key on ks, for the row r with key k on ks' *)
Lemma filter_other_key : forall ks ks' k rows r,
    NoDup (List.map (row_key_on ks) rows) -> NoDup (List.map (row_key_on ks') rows) ->
    In r rows -> row_key_on ks' r = k ->
    filter (fun v => negb (value_eqb (row_key_on ks' v) k)) rows =
      filter (fun v => negb (value_eqb (row_key_on ks v) (row_key_on ks r))) rows.
Proof.
  intros * H_nd H_nd' H_r E_k. apply filter_ext_in. intros v H_v.
  destruct (value_eqb (row_key_on ks' v) k) eqn:E1, (value_eqb (row_key_on ks v) (row_key_on ks r)) eqn:E2;
    try reflexivity; exfalso.
  1:{ apply value_eqb_eq in E1. subst k.
      rewrite (NoDup_map_inj _ _ _ _ _ _ H_nd' H_v H_r E1), value_eqb_refl in E2. discriminate. }
  1:{ apply value_eqb_eq in E2.
      rewrite (NoDup_map_inj _ _ _ _ _ _ H_nd H_v H_r E2), E_k, value_eqb_refl in E1. discriminate. }
Qed.

Lemma uniq_update_of_spec : forall ictx keys e ks l x ka k new,
    uniq_update_of ictx keys e = Some (ks, l, x, ka, k, new) ->
    exists u, uniq_fold_of e = Some (ks, u) /\ update_of u = Some (l, x, ka, k, new) /\
                has_key ictx [ka] l = true /\ has_post_key keys ks u = true /\ x <> "_r" /\
                free_immut_in "_r" l = false /\ free_immut_in "_r" k = false /\ free_immut_in "_r" new = false.
Proof.
  unfold uniq_update_of; intros * H.
  destruct (uniq_fold_of e) as [ [ ks' u ] | ]; [ | discriminate ].
  destruct (update_of u) as [ [ [ [ [ l' x' ] ka' ] k' ] new' ] | ] eqn:E; [ | discriminate ].
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <- <-. split_conds. eexists; intuition eauto.
Qed.

Lemma uniq_entries_wf : forall ks rows, dict_wf (uniq_entries ks rows).
Proof.
  induction rows; cbn [uniq_entries dict_wf]; [ exact I | apply dict_insert_preserve_dict_wf; assumption ].
Qed.

(* A unique index does not see the order of rows with distinct keys *)
Lemma uniq_entries_perm : forall ks xs ys,
    NoDup (List.map (row_key_on ks) xs) -> Permutation xs ys -> uniq_entries ks xs = uniq_entries ks ys.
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

Lemma uniq_update_where_of_spec : forall ictx keys e ks l x p new t,
    uniq_update_where_of ictx keys e = Some (ks, l, x, p, new, t) ->
    uniq_fold_of e = Some (ks, EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t)))) /\
      has_key ictx ks l = true /\
      has_post_key keys ks (EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t)))) = true /\
      x <> "_tup" /\ x <> "_acc" /\ free_immut_in "_tup" new = false /\ free_immut_in "_acc" new = false.
Proof.
  unfold uniq_update_where_of; intros * H.
  destruct (uniq_fold_of e) as [ [ ks' u ] | ] eqn:E_f; [ | discriminate ].
  destruct (map_if_of u) as [ [ [ [ [ l' x' ] p' ] new' ] t' ] | ] eqn:E; [ | discriminate ].
  destruct (has_key ictx ks' l' && has_post_key keys ks' u) eqn:E_k; [ | discriminate ].
  injection H as <- <- <- <- <- <-. apply Bool.andb_true_iff in E_k as [ ? ? ].
  apply map_if_of_spec in E as (-> & ?). auto 7.
Qed.

Lemma uniq_delete_where_of_spec : forall e ks l x p t1 t2,
    uniq_delete_where_of e = Some (ks, l, x, p, t1, t2) ->
    uniq_fold_of e = Some (ks, flatmap_filter_list l x (EUnop ONot p) x t1 t2).
Proof.
  unfold uniq_delete_where_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  rewrite String.eqb_eq in *. injection H as <- <- <- <- <- <-. subst. reflexivity.
Qed.

Lemma uniq_entries_delete_rows : forall ks rows L,
    fold_right (fun v d => dict_delete (row_key_on ks v) d) (uniq_entries ks rows) L
    = uniq_entries ks (filter (fun w => negb (existsb (fun v => value_eqb (row_key_on ks v) (row_key_on ks w)) L)) rows).
Proof.
  induction L as [ | v L IH ]; cbn [fold_right existsb].
  1: rewrite filter_all; [ reflexivity | intros; reflexivity ].
  rewrite IH, <- uniq_entries_delete. f_equal. clear IH.
  induction rows as [ | w rows IHr ]; [ reflexivity | ].
  cbn [filter]. rewrite (value_eqb_sym (row_key_on ks v) (row_key_on ks w)).
  destruct (existsb (fun v0 => value_eqb (row_key_on ks v0) (row_key_on ks w)) L); cbn [negb filter];
    destruct (value_eqb (row_key_on ks w) (row_key_on ks v)); cbn [negb orb filter]; rewrite IHr; reflexivity.
Qed.

Lemma filter_rows_in : forall ks (g : value -> bool) rows L,
    NoDup (List.map (row_key_on ks) rows) -> Permutation L (filter g rows) ->
    filter (fun w => negb (existsb (fun v => value_eqb (row_key_on ks v) (row_key_on ks w)) L)) rows
    = filter (fun w => negb (g w)) rows.
Proof.
  intros * H_nd H_p. apply filter_ext_in. intros w H_w. f_equal.
  destruct (g w) eqn:E_g.
  1:{ apply existsb_exists. exists w. split; [ | apply value_eqb_refl ].
      eapply Permutation_in; [ apply Permutation_sym, H_p | apply filter_In; auto ]. }
  1:{ apply Bool.not_true_iff_false. intro H. apply existsb_exists in H as (v & H_v & E_v).
      apply value_eqb_eq in E_v. apply (Permutation_in _ H_p), filter_In in H_v as [ H_v E_gv ].
      rewrite (NoDup_map_inj _ _ _ _ _ _ H_nd H_v H_w E_v), E_g in E_gv. discriminate. }
Qed.

Lemma uniq_entries_insert_rows : forall ks (f : value -> value) rows L,
    fold_right (fun v d => dict_insert (row_key_on ks (f v)) (f v) d) (uniq_entries ks rows) L
    = uniq_entries ks (List.map f L ++ rows).
Proof.
  induction L as [ | v L IH ]; cbn [fold_right List.map app uniq_entries]; [ reflexivity | rewrite IH; reflexivity ].
Qed.

Lemma uniq_update_rows : forall ks (g : value -> bool) (f : value -> value) rows L,
    NoDup (List.map (row_key_on ks) rows) ->
    NoDup (List.map (row_key_on ks) (List.map (fun v => if g v then f v else v) rows)) ->
    Permutation L (filter g rows) ->
    fold_right (fun v d => dict_insert (row_key_on ks (f v)) (f v) d)
      (fold_right (fun v d => dict_delete (row_key_on ks v) d) (uniq_entries ks rows) L) L
    = uniq_entries ks (List.map (fun v => if g v then f v else v) rows).
Proof.
  intros * H_nd H_nd' H_p.
  rewrite uniq_entries_delete_rows, (filter_rows_in _ _ _ _ H_nd H_p), uniq_entries_insert_rows.
  assert (H_m : Permutation (List.map f L ++ filter (fun v => negb (g v)) rows)
                  (List.map (fun v => if g v then f v else v) rows)).
  1:{ eapply perm_trans; [ apply Permutation_app_tail, Permutation_map, H_p | ].
      apply Permutation_sym, map_if_partition. }
  apply uniq_entries_perm; [ | exact H_m ].
  eapply Permutation_NoDup; [ apply Permutation_map, Permutation_sym, H_m | exact H_nd' ].
Qed.

Lemma fold_delete_dict : forall ks d L,
    fold_right (fun v a => interp_binop ODelete a (row_key_on ks v)) (VDict d) L
    = VDict (fold_right (fun v d => dict_delete (row_key_on ks v) d) d L).
Proof.
  induction L as [ | v L IH ]; cbn [fold_right]; [ reflexivity | rewrite IH; reflexivity ].
Qed.

Lemma fold_insert_dict : forall ks (f : value -> value) d L,
    fold_right (fun v a => interp_ternop OInsert a (row_key_on ks (f v)) (f v)) (VDict d) L
    = VDict (fold_right (fun v d => dict_insert (row_key_on ks (f v)) (f v) d) d L).
Proof.
  induction L as [ | v L IH ]; cbn [fold_right]; [ reflexivity | rewrite IH; reflexivity ].
Qed.

Lemma eq_on_attrs_key_conj : forall ks x e2,
    eq_on_attrs ks (EVar x) e2 = key_conj x (List.map (fun a => (a, EAccess e2 a)) ks).
Proof.
  induction ks as [ | a [ | b ks ] IH ]; intros; [ reflexivity | reflexivity | ].
  change (eq_on_attrs (a :: b :: ks) (EVar x) e2)
    with (EBinop OAnd (EBinop OEq (EAccess (EVar x) a) (EAccess e2 a)) (eq_on_attrs (b :: ks) (EVar x) e2)).
  rewrite IH. reflexivity.
Qed.

(* The stored unique index of the rows l on a key they are declared to have, if there is one *)
Fixpoint uniq_scan_aux (ictx all : list invariant) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | IndexInv _ _ _ _ ti :: ictx =>
      match uniq_fold_of ti with
      | Some (ks, _) =>
          if has_key all ks l then
            match uniq_aux all ks l with
            | Some aux => Some aux
            | None => uniq_scan_aux ictx all l
            end
          else uniq_scan_aux ictx all l
      | None => uniq_scan_aux ictx all l
      end
  | _ :: ictx => uniq_scan_aux ictx all l
  end.

(* A scan of rows with a key is a scan of the values of their index on it *)
Definition uniq_scan_head (ictx : list invariant) (e : expr) : expr :=
  match e with
  | EUnop OBagOfList l =>
      match uniq_scan_aux ictx ictx l with
      | Some aux => EUnop ODictValues aux
      | None => e
      end
  | _ => e
  end.

Lemma uniq_scan_aux_spec : forall ictx all l aux,
    uniq_scan_aux ictx all l = Some aux -> exists ks, has_key all ks l = true /\ uniq_aux all ks l = Some aux.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [uniq_scan_aux]; intros * H; [ discriminate | ].
  destruct i; try (apply IH; exact H).
  destruct (uniq_fold_of to_idx) as [ [ ks ? ] | ]; [ | apply IH; exact H ].
  destruct (has_key all ks l) eqn:E_k; [ | apply IH; exact H ].
  destruct (uniq_aux all ks l) eqn:E_a; [ injection H as ->; eauto | apply IH; exact H ].
Qed.

Lemma dict_insert_absent_perm : forall k v (d : list (value * value)),
    dict_lookup k d = None -> Permutation (List.map snd (dict_insert k v d)) (v :: List.map snd d).
Proof.
  induction d as [ | [ k' v' ] d IH ]; cbn [dict_insert dict_lookup List.map snd]; intros H; [ reflexivity | ].
  destruct (value_ltb k k'); [ reflexivity | ].
  destruct (value_eqb k k') eqn:E; [ discriminate | ]. cbn [List.map snd].
  rewrite (IH H). apply perm_swap.
Qed.

Lemma uniq_entries_values : forall ks rows,
    NoDup (List.map (row_key_on ks) rows) -> Permutation (List.map snd (uniq_entries ks rows)) rows.
Proof.
  induction rows as [ | v rows IH ]; cbn [uniq_entries List.map]; intros H_nd; [ reflexivity | ].
  inversion H_nd as [ | ? ? H_nin H_nd' ]; subst.
  rewrite dict_insert_absent_perm; [ apply perm_skip, IH, H_nd' | ].
  destruct (dict_lookup _ _) as [ r | ] eqn:E; [ exfalso | reflexivity ].
  apply uniq_lookup_Some in E as [ H_r E_k ]. apply H_nin. rewrite <- E_k. apply in_map; exact H_r.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_eq_on_attrs_key : forall ks (store env : locals) x y,
      ks <> nil -> NoDup ks ->
      interp_expr store env (eq_on_attrs ks (EVar x) (EVar y))
      = VBool (value_eqb (row_key_on ks (get_local env x)) (row_key_on ks (get_local env y))).
  Proof.
    intros * H_ne H_nd. rewrite eq_on_attrs_key_conj, interp_key_conj by (destruct ks; [ contradiction | discriminate ]).
    rewrite row_key_on_eqb by exact H_nd. f_equal.
    clear. induction ks as [ | a ks IH ]; cbn [List.map forallb fst snd]; [ reflexivity | rewrite IH; reflexivity ].
  Qed.

  Lemma uniq_fold_ty : forall (Gstore Genv : tenv) ks l rt,
      type_wf (TRecord rt) -> key_ok rt ks ->
      type_of Gstore Genv l (TList (TRecord rt)) ->
      type_of Gstore Genv (uniq_fold ks l) (uniq_ty (key_ty rt ks) rt).
  Proof.
    unfold uniq_fold, uniq_body, uniq_ty; intros * H_wf H_k H_l.
    pose proof (key_ty_wf _ _ H_wf H_k) as H_kt.
    assert (H_tup : map.get (map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (TDict Unranged (key_ty rt ks) (TRecord rt)))
                      "_tup" = Some (TRecord rt))
      by (rewrite map.get_put_diff by discriminate; apply map.get_put_same).
    econstructor; [ exact H_l | constructor; constructor; assumption | ].
    econstructor; [ constructor | constructor; apply map.get_put_same | | constructor; exact H_tup ].
    apply key_at_ty; assumption.
  Qed.

  #[global] Instance uniq_idx_ok (ks : list string) : ok (uniq_idx ks).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty uniq_idx].
    intros t H_wf H_is. unfold tbl_has_key in H_is.
    destruct ks as [ | a ks ]; [ discriminate | ].
    apply Bool.andb_true_iff in H_is as [ H_nd H_all ]. apply names_nodup_NoDup in H_nd.
    destruct t as [ | | | | | t | | | | ]; try (cbn in H_all; discriminate).
    destruct t as [ | | | | | | rt | | | ]; try (cbn in H_all; discriminate).
    assert (H_k : key_ok rt (a :: ks)).
    1:{ split; [ discriminate | split; [ exact H_nd | ] ]. apply Forall_forall. intros c H_c.
        rewrite forallb_forall in H_all. specialize (H_all c H_c). unfold tbl_has_attr in H_all.
        apply inb_true_iff in H_all. exact H_all. }
    inversion H_wf; subst. cbn [uniq_idx_ty].
    apply uniq_fold_ty; auto. constructor. apply map.get_put_same.
  Qed.

  Lemma uniq_fold_of_ty : forall (Gstore Genv : tenv) e ks l t,
      uniq_fold_of e = Some (ks, l) -> type_of Gstore Genv e t ->
      exists rt, type_of Gstore Genv l (TList (TRecord rt)) /\ key_ok rt ks /\ t = uniq_ty (key_ty rt ks) rt.
  Proof.
    intros * H_e H_t. apply uniq_fold_of_spec in H_e as (a & tup & acc & -> & H_ne & H_nd & H_nn).
    inversion H_t; subst. unfold uniq_body in *.
    lazymatch goal with H : type_of _ _ (ETernop _ _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_ternop _ _ _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar tup) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get _ tup = Some _ |- _ =>
      rewrite map.get_put_diff, map.get_put_same in H by congruence; injection H as -> end.
    lazymatch goal with H : type_of _ _ (EAtom _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_atom _ _ |- _ => inversion H; subst; clear H end;
      lazymatch goal with
         | H_k : type_of _ _ (key_at _ (EVar tup)) _ |- _ =>
             destruct (key_at_var_record _ _ _ _ _ H_nn H_k) as [ rt E ];
             destruct (key_at_ty_inv _ _ _ _ _ _ E H_nd H_nn H_k) as [ H_ok -> ];
             rewrite map.get_put_diff, map.get_put_same in E by congruence; injection E as ->;
             exists rt; split; [ assumption | split; [ exact H_ok | reflexivity ] ]
         end.
  Qed.

  Lemma interp_uniq_fold_of : forall e ks l (store env : locals),
      uniq_fold_of e = Some (ks, l) ->
      interp_expr store env e = uniq_of ks (interp_expr store env l).
  Proof.
    intros * H. apply uniq_fold_of_spec in H as (a & tup & acc & -> & H_ne & _).
    rewrite interp_EFold. destruct (interp_expr store env l); try reflexivity. cbn [uniq_of].
    induction l0 as [ | v rows IH ]; cbn [fold_right uniq_entries]; [ reflexivity | ].
    rewrite IH. unfold uniq_body. cbn [interp_expr interp_ternop]. unfold get_local.
    rewrite map.get_put_same, (interp_key_at _ _ _ _ v) by (rewrite map.get_put_diff, map.get_put_same by congruence; reflexivity).
    rewrite map.get_put_diff, map.get_put_same by congruence. reflexivity.
  Qed.

  Lemma interp_row_key : forall (store env : locals) x attr v,
      map.get env x = Some v -> interp_expr store env (EAccess (EVar x) attr) = row_key attr v.
  Proof.
    intros * H. cbn [interp_expr]. unfold get_local. rewrite H. reflexivity.
  Qed.

  Lemma key_of_inv_sound : forall ictx i ks l (store env : locals),
      In i ictx -> key_of_inv i = Some (ks, l) -> holds_all store ictx ->
      exists rows, interp_expr store env l = VList rows /\ NoDup (List.map (row_key_on ks) rows).
  Proof.
    intros * H_in H_i H_h.
    apply key_of_inv_spec in H_i as (tbl & path & row & r2 & t1 & t2 & -> & -> & H_ne & H_nd & H_nn).
    unfold holds_all in H_h. rewrite Forall_forall in H_h. specialize (H_h _ H_in). cbn [inv_holds] in H_h.
    destruct (map.get store tbl) as [ v | ] eqn:E; [ | contradiction ].
    destruct (value_at v path) as [ [] | ] eqn:E_p; try contradiction.
    assert (E_l : forall env', interp_expr store env' (access_path (ELoc tbl) path) = VList l).
    { intros. apply interp_access_path. cbn [interp_expr]. unfold get_local. rewrite E. exact E_p. }
    exists l. split; [ apply E_l | ].
    apply (Forall_count_one_iff_NoDup _ _ value_eqb (row_key_on ks) l value_eqb_true_iff).
    rewrite Forall_forall in *. intros r H_r. specialize (H_h r H_r).
    rewrite interp_EBinop, interp_EUnop in H_h.
    rewrite interp_filter_list with (g := fun v => value_eqb (row_key_on ks v) (row_key_on ks r)) in H_h.
    2:{ intros w. rewrite interp_eq_on_attrs_key by assumption. unfold get_local.
        rewrite map.get_put_same, map.get_put_diff, map.get_put_same by congruence. reflexivity. }
    rewrite E_l in H_h. cbn [interp_unop interp_binop interp_atom] in H_h.
    injection H_h as H_h. apply value_eqb_true_iff in H_h. injection H_h as H_h. lia.
  Qed.

  Lemma has_key_sound : forall ictx ks l (store env : locals),
      has_key ictx ks l = true -> holds_all store ictx ->
      exists rows, interp_expr store env l = VList rows /\ NoDup (List.map (row_key_on ks) rows).
  Proof.
    intros * H_k H_h. apply has_key_spec in H_k as (i & H_in & H_i).
    eapply key_of_inv_sound; eassumption.
  Qed.

  Lemma uniq_aux_correct : forall (Gstore Genv : tenv) ictx ks l aux rt,
      Forall (inv_wf Gstore) ictx -> uniq_aux ictx ks l = Some aux ->
      type_of Gstore Genv l (TList (TRecord rt)) ->
      type_of Gstore Genv aux (uniq_ty (key_ty rt ks) rt) /\
        forall (store env : locals), holds_all store ictx ->
                                     interp_expr store env aux = uniq_of ks (interp_expr store env l).
  Proof.
    intros * H_ictx H_aux H_l.
    apply uniq_aux_spec in H_aux as (tbl & id_path & aux_path & h & ti & H_in & H_ti & -> & ->).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (uniq_fold_of_ty _ _ _ _ _ _ H_ti H_t) as (rt' & H_h & _ & ->).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
        exact H_aux. }
    1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), (interp_uniq_fold_of _ _ _ _ _ H_ti).
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition uniq_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := uniq_read_head ictx.

  Theorem uniq_read_rule_sound : expr_rule_ictx_sound (locals := locals) uniq_read_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, uniq_read_rule, uniq_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (uniq_fold_of e) as [ [ ks l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (uniq_aux ictx ks l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_l & H_k & ->).
        eapply uniq_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (uniq_fold_of e) as [ [ ks l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (uniq_aux ictx ks l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_l & H_k & ->).
        eapply uniq_aux_correct in E_aux as [ _ H_aux ]; [ | eassumption .. ].
        rewrite H_aux by exact H_h. symmetry. apply interp_uniq_fold_of; exact E_f. }
  Qed.

  (* The typing and meaning of an index of the rows removed by key k on ks' *)
  Lemma uniq_delete_of_ty : forall (Gstore Genv : tenv) e ks ks' l k t,
      tenv_wf Gstore -> tenv_wf Genv ->
      uniq_delete_of e = Some (ks, ks', l, k) -> type_of Gstore Genv e t ->
      exists rt, t = uniq_ty (key_ty rt ks) rt /\ type_wf (TRecord rt) /\ type_of Gstore Genv l (TList (TRecord rt)) /\
                   key_ok rt ks /\ key_ok rt ks' /\ type_of Gstore Genv k (key_ty rt ks').
  Proof.
    intros * H_Gs H_Ge E H_e. apply uniq_delete_of_spec in E as (x & t1 & t2 & E_f & H_free & H_nd & H_nn).
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_F & H_k & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p).
    inversion E_tr; subst.
    lazymatch goal with H : type_of _ _ (EUnop ONot _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    destruct (key_eq_ty_inv _ _ _ _ _ _ H_nd H_nn H_free ltac:(eassumption)) as (rt' & E_rt & H_k' & H_kk).
    injection E_rt as ->.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    eauto 10.
  Qed.

  Lemma interp_uniq_delete_of : forall e ks ks' l k (store env : locals),
      uniq_delete_of e = Some (ks, ks', l, k) ->
      interp_expr store env e =
        match interp_expr store env l with
        | VList rows =>
            VDict (uniq_entries ks
                     (filter (fun v => negb (value_eqb (row_key_on ks' v) (interp_expr store env k))) rows))
        | _ => VUnit
        end.
  Proof.
    intros * E. apply uniq_delete_of_spec in E as (x & t1 & t2 & E_f & H_free & _).
    rewrite (interp_uniq_fold_of _ _ _ _ _ E_f).
    rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key_on ks' v) (interp_expr store env k))).
    2:{ intros v.
        transitivity (interp_unop ONot (interp_expr store (map.put env x v) (EBinop OEq (key_at ks' (EVar x)) k)));
          [ reflexivity | rewrite interp_key_eq by exact H_free; reflexivity ]. }
    destruct (interp_expr store env l); reflexivity.
  Qed.

  Theorem uniq_delete_head_sound : expr_rule_sound (locals := locals) uniq_delete_head.
  Proof.
    unfold expr_rule_sound, uniq_delete_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (uniq_delete_of e) as [ [ [ [ ks ks' ] l ] k ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (names_eqb ks ks') eqn:E_a; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply names_eqb_eq in E_a; subst ks'.
    destruct (uniq_delete_of_ty _ _ _ _ _ _ _ _ H_Gs H_Ge E H_e)
      as (rt & -> & H_wf & H_l & H_k & _ & H_kk).
    pose proof E as E'. apply uniq_delete_of_spec in E' as (_ & _ & _ & _ & _ & H_nd & H_nn).
    split.
    1: econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_kk ].
    1:{ intros store env _ _. rewrite (interp_uniq_delete_of _ _ _ _ _ _ _ E).
        cbn [interp_expr]. rewrite (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold ks l H_nd H_nn)).
        destruct (interp_expr store env l); try reflexivity. cbn [uniq_of interp_binop].
        rewrite uniq_entries_delete. reflexivity. }
  Qed.

  Definition uniq_cross_delete_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if cross_delete_ok ictx e then uniq_cross_delete_head e else e.

  Lemma has_key_nodup : forall ictx ks l, has_key ictx ks l = true -> NoDup ks /\ ks <> nil.
  Proof.
    intros * H. apply has_key_spec in H as (i & _ & H). apply key_of_inv_spec in H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ? & ?).
    auto.
  Qed.

  Theorem uniq_cross_delete_rule_sound : expr_rule_ictx_sound (locals := locals) uniq_cross_delete_rule.
  Proof.
    apply (gated_ictx_expr_rule_ictx_sound (fun ictx _ => cross_delete_ok ictx)).
    unfold cross_delete_ok, uniq_cross_delete_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (uniq_delete_of e) as [ [ [ [ ks ks' ] l ] k ] | ] eqn:E; [ | discriminate ].
    apply Bool.andb_true_iff in H_ok as [ H_ok H_free ]. apply Bool.andb_true_iff in H_ok as [ H_key H_key' ].
    apply Bool.negb_true_iff in H_free.
    destruct (has_key_nodup _ _ _ H_key) as [ H_nd H_nn ]. destruct (has_key_nodup _ _ _ H_key') as [ H_nd' H_nn' ].
    destruct (uniq_delete_of_ty _ _ _ _ _ _ _ _ H_Gs H_Ge E H_e)
      as (rt & -> & H_wf & H_l & H_k & H_k' & H_kk).
    split.
    1:{ econstructor.
        1: econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_kk ].
        1: apply uniq_fold_ty; eassumption.
        econstructor; [ constructor | apply uniq_fold_ty; [ eassumption | eassumption | ] | ].
        1: apply not_free_immut_put_ty2; assumption.
        apply key_at_ty; [ apply map.get_put_same | exact H_k ]. }
    1:{ intros store env H_h _ _.
        destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_rnd).
        destruct (has_key_sound _ _ _ store env H_key' H_h) as (rows' & E_l' & H_rnd').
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
        rewrite (interp_uniq_fold_of (uniq_fold ks' l) ks' l), (interp_uniq_fold_of (uniq_fold ks l) ks l)
          by (apply uniq_fold_of_uniq_fold; assumption).
        rewrite E_l. cbn [uniq_of interp_binop].
        destruct (dict_lookup (interp_expr store env k) (uniq_entries ks' rows)) as [ r | ] eqn:E_r.
        1:{ change (interp_expr ?s ?en (EBinop ODelete ?a ?b))
              with (interp_binop ODelete (interp_expr s en a) (interp_expr s en b)).
            rewrite (interp_uniq_fold_of (uniq_fold ks l) ks l) by (apply uniq_fold_of_uniq_fold; assumption).
            rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_free), E_l. cbn [uniq_of interp_binop].
            rewrite (interp_key_at _ _ _ _ r) by apply map.get_put_same.
            apply uniq_lookup_Some in E_r as [ H_r E_k ].
            rewrite (filter_other_key _ _ _ _ _ H_rnd H_rnd' H_r E_k), uniq_entries_delete. reflexivity. }
        1:{ rewrite filter_all; [ reflexivity | ]. intros v H_v.
            rewrite (proj2 (Bool.negb_true_iff _)); [ reflexivity | ].
            apply Bool.not_true_iff_false. intros E_v. apply value_eqb_eq in E_v.
            exact (uniq_lookup_None _ _ _ E_r v H_v E_v). } }
  Qed.

  Lemma key_filter_of_spec : forall e ks l k,
      key_filter_of e = Some (ks, l, k) ->
      exists x t1 t2, e = flatmap_filter_bag (EUnop OBagOfList l) x (EBinop OEq (key_at ks (EVar x)) k) x t1 t2 /\
                        free_immut_in x k = false /\ NoDup ks /\ ks <> nil.
  Proof.
    unfold key_filter_of; intros * H.
    repeat (destruct_match_hyp; try discriminate).
    destruct (key_eq_of _ _) as [ [ ks' k' ] | ] eqn:E_k; [ | discriminate ].
    cbn [option_map] in H. injection H as <- <- <-. split_conds.
    apply key_eq_of_spec in E_k as (-> & ? & ? & ?). eauto 7.
  Qed.

  Lemma key_filter_list_of_spec : forall e ks l k,
      key_filter_list_of e = Some (ks, l, k) ->
      exists x t1 t2, e = flatmap_filter_list l x (EBinop OEq (key_at ks (EVar x)) k) x t1 t2 /\
                        free_immut_in x k = false /\ NoDup ks /\ ks <> nil.
  Proof.
    unfold key_filter_list_of; intros * H.
    repeat (destruct_match_hyp; try discriminate).
    destruct (key_eq_of _ _) as [ [ ks' k' ] | ] eqn:E_k; [ | discriminate ].
    cbn [option_map] in H. injection H as <- <- <-. split_conds.
    apply key_eq_of_spec in E_k as (-> & ? & ? & ?). eauto 7.
  Qed.

  Definition uniq_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if lookup_ok ictx e then uniq_lookup_head e else e.

  Theorem uniq_lookup_rule_sound : expr_rule_ictx_sound (locals := locals) uniq_lookup_rule.
  Proof.
    apply (gated_ictx_expr_rule_ictx_sound (fun ictx _ => lookup_ok ictx)).
    unfold lookup_ok, lookup_key_of, uniq_lookup_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (key_filter_of e) as [ [ [ ks l ] k ] | ] eqn:E_lk.
    1:{ apply Bool.andb_true_iff in H_ok as [ H_key _ ].
        apply key_filter_of_spec in E_lk as (x & t1 & t2 & -> & H_free & H_nd & H_nn).
        apply filter_bag_ty_inv in H_e as (tr & -> & H_l & H_p).
        destruct (key_eq_ty_inv _ _ _ _ _ _ H_nd H_nn H_free H_p) as (rt & -> & H_k & H_kk).
        pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        split.
        1:{ econstructor; [ econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_kk ] | | ].
            1: constructor; constructor; assumption.
            econstructor; [ constructor | constructor; constructor; assumption | constructor; apply map.get_put_same ]. }
        1:{ intros store env H_h _ _.
            destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_rnd).
            rewrite interp_filter_bag with (g := fun v => value_eqb (row_key_on ks v) (interp_expr store env k))
              by (intros; apply interp_key_eq; exact H_free).
            rewrite E_l.
            cbn [interp_expr]. rewrite (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold ks l H_nd H_nn)), E_l.
            cbn [uniq_of interp_binop]. rewrite uniq_lookup_filter by exact H_rnd.
            destruct (dict_lookup _ _); [ | reflexivity ].
            cbn [interp_expr interp_atom interp_binop]. unfold get_local. rewrite map.get_put_same. reflexivity. } }
    destruct (key_filter_list_of e) as [ [ [ ks l ] k ] | ] eqn:E_lk'; [ | discriminate ].
    apply Bool.andb_true_iff in H_ok as [ H_key _ ].
    apply key_filter_list_of_spec in E_lk' as (x & t1 & t2 & -> & H_free & H_nd & H_nn).
    apply filter_ty_inv in H_e as (tr & -> & H_l & H_p).
    destruct (key_eq_ty_inv _ _ _ _ _ _ H_nd H_nn H_free H_p) as (rt & -> & H_k & H_kk).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ econstructor; [ econstructor; [ constructor | apply uniq_fold_ty; eassumption | exact H_kk ] | | ].
        1: constructor; constructor; assumption.
        econstructor; [ constructor | constructor; apply map.get_put_same | constructor; constructor; assumption ]. }
    1:{ intros store env H_h _ _.
        destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_rnd).
        rewrite interp_filter_list with (g := fun v => value_eqb (row_key_on ks v) (interp_expr store env k))
          by (intros; apply interp_key_eq; exact H_free).
        rewrite E_l.
        cbn [interp_expr]. rewrite (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold ks l H_nd H_nn)), E_l.
        cbn [uniq_of interp_binop]. rewrite uniq_lookup_filter by exact H_rnd.
        destruct (dict_lookup _ _); [ | reflexivity ].
        cbn [interp_expr interp_atom interp_binop]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Lemma post_keys_sound : forall ictx x e ks u (Gstore Genv : tenv) t (store env : locals),
      type_of Gstore Genv e t -> has_post_key (post_keys ictx x e) ks u = true ->
      holds_all (map.put store x (interp_expr store env e)) ictx ->
      exists rows, interp_expr store env u = VList rows /\ NoDup (List.map (row_key_on ks) rows).
  Proof.
    intros * H_e H_k H_h.
    unfold has_post_key in H_k. apply existsb_exists in H_k as ([ ks' u' ] & H_in & H_eq).
    apply Bool.andb_true_iff in H_eq as [ E1 E2 ]. apply names_eqb_eq in E1. apply expr_eqb_true in E2.
    subst ks' u'.
    unfold post_keys in H_in. apply in_flat_map in H_in as (i & H_i & H_in).
    destruct (post_key_of x e i) as [ [ a v ] | ] eqn:E_i; [ | destruct H_in ].
    destruct H_in as [ E | [] ]. injection E as -> ->.
    unfold post_key_of in E_i. destruct i as [ tbl path row cond | ]; try discriminate.
    destruct (String.eqb tbl x) eqn:E_x; try discriminate. apply String.eqb_eq in E_x; subst tbl.
    destruct (key_of_inv (ConstraintInv x path row cond)) as [ [ ks0 l0 ] | ] eqn:E_k; try discriminate.
    destruct (field_at e path) as [ u0 | ] eqn:E_f; try discriminate.
    injection E_i as <- <-.
    pose proof E_k as E_k'.
    apply key_of_inv_spec in E_k' as (tbl & path' & row' & r2 & t1 & t2 & E_inv & -> & _ & _ & _).
    injection E_inv as <- <- _ _.
    destruct (key_of_inv_sound _ _ _ _ _ env H_i E_k H_h) as (rows & E_rows & H_nd).
    exists rows. split; [ | exact H_nd ].
    rewrite <- E_rows. symmetry. apply interp_access_path.
    cbn [interp_expr]. unfold get_local. rewrite map.get_put_same.
    eapply field_at_sound; eassumption.
  Qed.

  Lemma delete_insert_ty : forall (Gstore Genv : tenv) ks l x ka k new rt kat,
      tenv_wf Gstore -> tenv_wf Genv -> type_wf (TRecord rt) ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore (map.put Genv x (TRecord rt)) new (TRecord rt) ->
      key_ok rt ks -> access_record rt ka = Success kat -> type_of Gstore Genv k kat ->
      x <> "_r" -> free_immut_in "_r" l = false -> free_immut_in "_r" k = false ->
      free_immut_in "_r" new = false -> free_immut_in x k = false ->
      type_of Gstore Genv (delete_insert ks l x ka k new) (uniq_ty (key_ty rt ks) rt).
  Proof.
    intros * H_Gs H_Ge H_wf H_l H_new H_a H_ka H_k H_x H_rl H_rk H_rn H_xk. unfold delete_insert.
    destruct (key_ok_single _ _ _ H_ka) as [ H_ka1 E_ka ].
    econstructor.
    1: econstructor; [ constructor | apply uniq_fold_ty; eassumption | rewrite <- E_ka; exact H_k ].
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
    destruct (uniq_update_of ictx keys e) as [ [ [ [ [ [ ks l ] x ] ka ] k ] new ] | ] eqn:E; [ | exact H_e ].
    apply uniq_update_of_spec in E as (u & E_f & E_u & _ & _ & H_x & H_rl & H_rk & H_rn).
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_u & H_a & ->).
    destruct (update_of_ty _ _ _ _ _ _ _ _ _ E_u H_u) as (rt' & kat & E_t & H_l & H_new & H_ka & H_k).
    injection E_t as <-.
    pose proof (update_of_spec _ _ _ _ _ _ E_u) as (? & _ & H_xk).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    eapply delete_insert_ty; eassumption.
  Qed.

  Lemma uniq_update_head_sem : forall ictx keys (store env : locals) e,
      holds_all store ictx ->
      (forall ks u, has_post_key keys ks u = true ->
                    exists rows, interp_expr store env u = VList rows /\ NoDup (List.map (row_key_on ks) rows)) ->
      interp_expr store env (uniq_update_head ictx keys e) = interp_expr store env e.
  Proof.
    unfold uniq_update_head; intros * H_h H_keys.
    destruct (uniq_update_of ictx keys e) as [ [ [ [ [ [ ks l ] x ] ka ] k ] new ] | ] eqn:E; [ | reflexivity ].
    pose proof E as E'. apply uniq_update_of_spec in E' as (u0 & E_f0 & _).
    apply uniq_fold_of_spec in E_f0 as (_ & _ & _ & _ & _ & H_nd & H_nn). clear u0.
    apply uniq_update_of_spec in E as (u & E_f & E_u & H_ka & H_post & H_x & H_rl & H_rk & H_rn).
    pose proof (update_of_spec _ _ _ _ _ _ E_u) as (? & _ & H_xk).
    destruct (has_key_sound _ _ _ store env H_ka H_h) as (rows & E_l & H_rnd).
    destruct (H_keys _ _ H_post) as (urows & E_ur & H_rnd').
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
    rewrite (interp_uniq_fold_of (uniq_fold [ka] l) [ka] l), (interp_uniq_fold_of (uniq_fold ks l) ks l)
      by (apply uniq_fold_of_uniq_fold; solve [ assumption | repeat constructor; intros [] | discriminate ]).
    rewrite E_l. cbn [uniq_of interp_binop]. fold K.
    destruct (dict_lookup K (uniq_entries [ka] rows)) as [ r | ] eqn:E_r.
    1:{ apply uniq_lookup_Some in E_r as [ H_r E_k ].
        rewrite (interp_uniq_fold_of _ ks _) by (apply uniq_fold_of_uniq_fold; assumption).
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
        change (dict_insert (row_key_on ks (g r)) (g r) (uniq_entries ks (filter (fun v => negb (value_eqb (row_key ka v) K)) rows)))
          with (uniq_entries ks (g r :: filter (fun v => negb (value_eqb (row_key ka v) K)) rows)).
        apply uniq_entries_perm; [ exact H_rnd' | ].
        exact (update_perm ka K g rows r H_rnd H_r E_k). }
    1:{ rewrite update_no_match; [ reflexivity | ]. intros v H_v E_v. exact (uniq_lookup_None _ _ _ E_r v H_v E_v). }
  Qed.

  Definition uniq_update_rule (ictx : list invariant) (x : string) (e : expr) : expr :=
    map_fields (uniq_update_head ictx (post_keys ictx x e)) e.

  Theorem uniq_update_rule_sound : assign_rule_ictx_sound (locals := locals) uniq_update_rule.
  Proof.
    unfold assign_rule_ictx_sound, uniq_update_rule; intros * H_Gs H_Ge H_ictx H_x H_e. split.
    1:{ eapply map_fields_ty; [ | exact H_e ]. intros; apply uniq_update_head_ty; assumption. }
    1:{ intros store env H_store H_env H_h H_post. eapply map_fields_sem; [ | exact H_e ].
        intros e' t' _. apply uniq_update_head_sem; [ exact H_h | ].
        intros ks u H_k. eapply post_keys_sound; eassumption. }
  Qed.

  Lemma map_if_ty_inv : forall (Gstore Genv : tenv) l x p new t tu,
      type_of Gstore Genv (EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t)))) tu ->
      exists tr, tu = TList tr /\ type_of Gstore Genv l (TList tr) /\ type_of Gstore (map.put Genv x tr) p TBool /\
                   type_of Gstore (map.put Genv x tr) new tr /\ type_of Gstore (map.put Genv x tr) (EAtom (ANil t)) (TList tr).
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar x) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ x _) x = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    eexists; eauto 6.
  Qed.

  Lemma uniq_update_where_head_ty : forall served ictx keys (Gstore Genv : tenv) e t,
      tenv_wf Gstore -> tenv_wf Genv -> type_of Gstore Genv e t ->
      type_of Gstore Genv (uniq_update_where_head served ictx keys e) t.
  Proof.
    unfold uniq_update_where_head; intros * H_Gs H_Ge H_e.
    destruct (uniq_update_where_of ictx keys e) as [ [ [ [ [ [ ks l ] x ] p ] new ] t0 ] | ] eqn:E; [ | exact H_e ].
    apply uniq_update_where_of_spec in E as (E_f & _ & _ & H_xt & H_xa & H_ft & H_fa).
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_u & H_a & ->).
    apply map_if_ty_inv in H_u as (tr & E_tr & H_l & H_p & H_new & H_nil). injection E_tr as <-.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    assert (H_rows : type_of Gstore Genv (rows_where served l x p t0 t0) (TList (TRecord rt))).
    1:{ apply rows_where_ty. apply TyEFlatmap_List with (t1 := TRecord rt); [ exact H_l | ].
        apply TyEIf; [ exact H_p | | exact H_nil ].
        apply TyEBinop with (t1 := TRecord rt) (t2 := TList (TRecord rt));
          [ constructor | constructor; apply map.get_put_same | exact H_nil ]. }
    set (G2 := map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (uniq_ty (key_ty rt ks) rt)).
    assert (H_tup2 : map.get G2 "_tup" = Some (TRecord rt))
      by (unfold G2; rewrite map.get_put_diff by discriminate; apply map.get_put_same).
    apply TyEFold with (t1 := TRecord rt); [ exact H_rows | | ].
    1:{ apply TyEFold with (t1 := TRecord rt); [ exact H_rows | apply uniq_fold_ty; assumption | ].
        fold G2. unfold uniq_remove_body, uniq_ty.
        apply TyEBinop with (t1 := TDict Unranged (key_ty rt ks) (TRecord rt)) (t2 := key_ty rt ks);
          [ constructor | constructor; apply map.get_put_same | ].
        apply key_at_ty; [ exact H_tup2 | exact H_a ]. }
    fold G2. unfold uniq_insert_body.
    apply TyELet with (t1 := TRecord rt).
    1:{ apply TyELet with (t1 := TRecord rt); [ constructor; exact H_tup2 | ].
        unfold G2. rewrite (Properties.map.put_put_diff _ "_acc" x) by congruence.
        rewrite (Properties.map.put_put_diff _ "_tup" x) by congruence.
        apply not_free_immut_put_ty2; [ exact H_fa | ]. apply not_free_immut_put_ty2; [ exact H_ft | ].
        exact H_new. }
    set (G3 := map.put G2 "_tup" (TRecord rt)).
    assert (H_tup3 : map.get G3 "_tup" = Some (TRecord rt)) by apply map.get_put_same.
    assert (H_acc3 : map.get G3 "_acc" = Some (uniq_ty (key_ty rt ks) rt))
      by (unfold G3; rewrite map.get_put_diff by discriminate; unfold G2; apply map.get_put_same).
    unfold uniq_body, uniq_ty in *.
    apply TyETernop with (t1 := TDict Unranged (key_ty rt ks) (TRecord rt)) (t2 := key_ty rt ks) (t3 := TRecord rt).
    1: constructor.
    1: constructor; exact H_acc3.
    1: apply key_at_ty; [ exact H_tup3 | exact H_a ].
    1: constructor; exact H_tup3.
  Qed.

  Lemma interp_uniq_insert_body : forall ks x new (store env : locals) v a,
      x <> "_tup" -> x <> "_acc" -> free_immut_in "_tup" new = false -> free_immut_in "_acc" new = false ->
      interp_expr store (map.put (map.put env "_tup" v) "_acc" a) (uniq_insert_body ks x new)
      = interp_ternop OInsert a (row_key_on ks (interp_expr store (map.put env x v) new))
          (interp_expr store (map.put env x v) new).
  Proof.
    intros * H_xt H_xa H_ft H_fa. unfold uniq_insert_body, uniq_body.
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    cbn [interp_expr]. erewrite interp_key_at by (rewrite map.get_put_same; reflexivity).
    unfold get_local.
    rewrite map.get_put_same, map.get_put_diff, map.get_put_same, map.get_put_diff, map.get_put_same by discriminate.
    rewrite (Properties.map.put_put_diff _ "_acc" x) by congruence.
    rewrite (Properties.map.put_put_diff _ "_tup" x) by congruence.
    rewrite <- (not_free_immut_put_sem new "_acc" store _ _ H_fa), <- (not_free_immut_put_sem new "_tup" store _ _ H_ft).
    reflexivity.
  Qed.

  Lemma uniq_update_where_head_sem : forall served ictx keys (Gstore Genv : tenv) (store env : locals) e t,
      tenv_wf Gstore -> tenv_wf Genv -> type_of Gstore Genv e t ->
      locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
      (forall ks u, has_post_key keys ks u = true ->
                    exists rows, interp_expr store env u = VList rows /\ NoDup (List.map (row_key_on ks) rows)) ->
      interp_expr store env (uniq_update_where_head served ictx keys e) = interp_expr store env e.
  Proof.
    unfold uniq_update_where_head; intros * H_Gs H_Ge H_e H_str H_env H_h H_keys.
    destruct (uniq_update_where_of ictx keys e) as [ [ [ [ [ [ ks l ] x ] p ] new ] t0 ] | ] eqn:E; [ | reflexivity ].
    apply uniq_update_where_of_spec in E as (E_f & H_key & H_post & H_xt & H_xa & H_ft & H_fa).
    destruct (has_key_nodup _ _ _ H_key) as [ H_nd H_nn ].
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_u & H_a & ->).
    apply map_if_ty_inv in H_u as (tr & E_tr & H_l & H_p & _ & _). injection E_tr as <-.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_l & H_rnd).
    destruct (H_keys _ _ H_post) as (urows & E_ur & H_rnd').
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v. rewrite E_l in H_v. inversion H_v; subst.
    destruct (interp_cond_in _ _ store env x p (TRecord rt) rows H_Gs H_Ge ltac:(assumption) H_str H_env H_p
                ltac:(assumption)) as (g & H_g).
    rewrite (interp_map_if_in _ _ _ _ _ _ _ g rows E_l H_g) in E_ur. injection E_ur as <-.
    destruct (interp_rows_where served _ _ _ _ _ t0 t0 _ _ E_l H_g) as (rs & E_rs & H_rs).
    rewrite (interp_uniq_fold_of _ _ _ _ _ E_f), (interp_map_if_in _ _ _ _ _ _ _ g rows E_l H_g).
    rewrite !interp_EFold, E_rs, (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold ks l H_nd H_nn)), E_l.
    cbn [uniq_of].
    rewrite <- (uniq_update_rows ks g (fun v => interp_expr store (map.put env x v) new) rows rs H_rnd H_rnd' H_rs).
    rewrite (fold_right_ext _ _ (fun w a => interp_expr store (map.put (map.put env "_tup" w) "_acc" a) (uniq_remove_body ks))
               (fun w a => interp_binop ODelete a (row_key_on ks w))).
    2:{ intros w a. unfold uniq_remove_body. cbn [interp_expr]. unfold get_local.
        rewrite map.get_put_same, (interp_key_at _ _ _ _ w) by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
        reflexivity. }
    rewrite fold_delete_dict.
    rewrite (fold_right_ext _ _ (fun w a => interp_expr store (map.put (map.put env "_tup" w) "_acc" a) (uniq_insert_body ks x new))
               (fun w a => interp_ternop OInsert a (row_key_on ks (interp_expr store (map.put env x w) new))
                             (interp_expr store (map.put env x w) new))).
    2:{ intros w a. apply interp_uniq_insert_body; assumption. }
    apply (fold_insert_dict ks (fun w => interp_expr store (map.put env x w) new)).
  Qed.

  Definition uniq_update_where_rule (served : list invariant -> expr -> string -> expr -> bool)
    (ictx : list invariant) (x : string) (e : expr) : expr :=
    map_fields (uniq_update_where_head (served ictx) ictx (post_keys ictx x e)) e.

  Theorem uniq_update_where_rule_sound : forall served, assign_rule_ictx_sound (locals := locals) (uniq_update_where_rule served).
  Proof.
    unfold assign_rule_ictx_sound, uniq_update_where_rule; intros served * H_Gs H_Ge H_ictx H_x H_e. split.
    1:{ eapply map_fields_ty; [ | exact H_e ]. intros; apply uniq_update_where_head_ty; assumption. }
    1:{ intros store env H_store H_env H_h H_post. eapply map_fields_sem; [ | exact H_e ].
        intros e' t' H_e'. apply (uniq_update_where_head_sem (served ictx) ictx _ Gstore Genv store env e' t'); try assumption.
        intros ks u H_k. eapply post_keys_sound; [ exact H_e | exact H_k | exact H_post ]. }
  Qed.

  Definition uniq_delete_where_rule (served : list invariant -> expr -> string -> expr -> bool)
    (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if delete_where_ok ictx e then uniq_delete_where_head (served ictx) e else e.

  Theorem uniq_delete_where_rule_sound : forall served, expr_rule_ictx_sound (locals := locals) (uniq_delete_where_rule served).
  Proof.
    intros served. apply (gated_dep_expr_rule_ictx_sound (fun ictx _ => delete_where_ok ictx) (fun ictx => uniq_delete_where_head (served ictx))).
    unfold delete_where_ok, uniq_delete_where_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (uniq_delete_where_of e) as [ [ [ [ [ [ ks l ] x ] p ] t1 ] t2 ] | ] eqn:E; [ | discriminate ].
    apply uniq_delete_where_of_spec in E as E_f.
    destruct (has_key_nodup _ _ _ H_ok) as [ H_nd H_nn ].
    destruct (uniq_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & H_F & H_a & ->).
    pose proof H_F as H_F'. apply filter_ty_inv in H_F' as (tr & E_tr & H_l & H_np).
    injection E_tr as <-.
    inversion H_np; subst.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ p _ |- _ => rename H into H_p end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFold with (t1 := TRecord rt).
        1:{ apply rows_where_ty. eapply filter_cond_ty; [ exact H_F | ]. intros tr H. inversion H; subst.
            lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end. assumption. }
        1: apply uniq_fold_ty; assumption.
        unfold uniq_remove_body, uniq_ty.
        apply TyEBinop with (t1 := TDict Unranged (key_ty rt ks) (TRecord rt)) (t2 := key_ty rt ks);
          [ constructor | constructor; apply map.get_put_same | ].
        apply key_at_ty; [ | exact H_a ].
        rewrite map.get_put_diff by discriminate; apply map.get_put_same. }
    1:{ intros store env H_h H_str H_env.
        destruct (has_key_sound _ _ _ store env H_ok H_h) as (rows & E_l & H_rnd).
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v. rewrite E_l in H_v. inversion H_v; subst.
        destruct (interp_cond_in _ _ store env x p (TRecord rt) rows H_Gs H_Ge ltac:(assumption) H_str H_env H_p
                    ltac:(assumption)) as (g & H_g).
        destruct (interp_rows_where (served ictx) _ _ _ _ _ t1 t2 _ _ E_l H_g) as (rs & E_rs & H_rs).
        rewrite (interp_uniq_fold_of _ _ _ _ _ E_f).
        rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (g v)) rows E_l).
        2:{ intros v H_in. cbn [interp_expr]. rewrite (H_g v H_in). reflexivity. }
        rewrite interp_EFold, E_rs, (interp_uniq_fold_of _ _ _ _ _ (uniq_fold_of_uniq_fold ks l H_nd H_nn)), E_l.
        cbn [uniq_of].
        rewrite (fold_right_ext _ _ (fun w a => interp_expr store (map.put (map.put env "_tup" w) "_acc" a) (uniq_remove_body ks))
                   (fun w a => interp_binop ODelete a (row_key_on ks w))).
        2:{ intros w a. unfold uniq_remove_body. cbn [interp_expr]. unfold get_local.
            rewrite map.get_put_same, (interp_key_at _ _ _ _ w) by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
            reflexivity. }
        rewrite fold_delete_dict, uniq_entries_delete_rows, (filter_rows_in _ _ _ _ H_rnd H_rs). reflexivity. }
  Qed.

  Definition uniq_scan_rule (ictx : list invariant) (_ : tenv) : expr -> expr := uniq_scan_head ictx.

  Theorem uniq_scan_rule_sound : expr_rule_ictx_sound (locals := locals) uniq_scan_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, uniq_scan_rule, uniq_scan_head.
    intros ictx Gstore H_Gs H_ictx.
    assert (H_ty : forall Genv l aux t, uniq_scan_aux ictx ictx l = Some aux -> type_of Gstore Genv l (TList t) ->
                                        exists ks rt, t = TRecord rt /\ has_key ictx ks l = true /\
                                                        type_of Gstore Genv aux (uniq_ty (key_ty rt ks) rt) /\
                                                        forall store env, holds_all store ictx ->
                                                                          interp_expr store env aux = uniq_of ks (interp_expr store env l)).
    1:{ intros * E H_l. apply uniq_scan_aux_spec in E as (ks & H_k & E_a).
        pose proof E_a as E_a'. apply uniq_aux_spec in E_a' as (tbl & id_path & aux_path & h & ti & H_in & H_ti & E_l & _).
        rewrite Forall_forall in H_ictx.
        subst l. destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & _ & H_t).
        destruct (uniq_fold_of_ty _ _ _ _ _ _ H_ti H_t) as (rt & H_h & _ & _).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => injection H as -> end.
        exists ks, rt. split; [ reflexivity | split; [ exact H_k | ] ].
        apply (uniq_aux_correct _ _ _ _ _ _ _ (proj2 (Forall_forall _ _) H_ictx) E_a H_l). }
    split.
    1:{ intros e t Genv _ H_Ge H_e. destruct e; try exact H_e. destruct o; try exact H_e.
        destruct (uniq_scan_aux ictx ictx e) as [ aux | ] eqn:E; [ | exact H_e ].
        inversion H_e; subst.
        lazymatch goal with H : type_of_unop OBagOfList _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ e (TList _) |- _ => rename H into H_l end.
        destruct (H_ty _ _ _ _ E H_l) as (ks & rt & -> & _ & H_aux & _).
        econstructor; [ constructor | exact H_aux ]. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct e; try reflexivity. destruct o; try reflexivity.
        destruct (uniq_scan_aux ictx ictx e) as [ aux | ] eqn:E; [ | reflexivity ].
        inversion H_e; subst.
        lazymatch goal with H : type_of_unop OBagOfList _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ e (TList _) |- _ => rename H into H_l end.
        destruct (H_ty _ _ _ _ E H_l) as (ks & rt & -> & H_k & _ & E_aux).
        destruct (has_key_sound _ _ _ store env H_k H_h) as (rows & E_rows & H_rnd).
        cbn [interp_expr]. rewrite (E_aux store env H_h), E_rows. cbn [uniq_of interp_unop].
        f_equal. apply Permutation_list_to_bag_eq, uniq_entries_values, H_rnd. }
  Qed.
End WithMap.
