Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.FlatmapForms fiat2.KeyForms fiat2.index.IndexInterface fiat2.index.IndexUtils
  fiat2.index.UniqueIndex.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

Local Ltac get_var := repeat (rewrite map.get_put_diff by discriminate); apply map.get_put_same.

(* A count index on a key of attributes, from each key to the number of rows with it; on the empty key, the
   number of rows *)

Definition count_body (ks : list string) : expr :=
  ETernop OInsert (EVar "_acc") (key_at ks (EVar "_tup"))
    (EBinop OPlus (EOptMatch (EBinop OLookup (EVar "_acc") (key_at ks (EVar "_tup"))) (EAtom (AInt 0)) "_n" (EVar "_n"))
       (EAtom (AInt 1))).

Definition count_fold (ks : list string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (count_body ks).

Definition count_ty (kt : type) : type := TDict Unranged kt TInt.

Definition keys_in (rt : list (string * type)) (ks : list string) : bool :=
  names_nodup ks && forallb (fun a => inb String.eqb a (List.map fst rt)) ks.

Definition count_idx_ty (ks : list string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => count_ty (key_ty rt ks)
  | _ => TUnit
  end.

Definition tbl_has_keys (ks : list string) (t : type) : bool :=
  match t with
  | TList (TRecord rt) => keys_in rt ks
  | _ => false
  end.

Definition count_idx (ks : list string) : IndexInterface.index :=
  IndexInterface.mk "_h" (count_fold ks (EVar "_h")) (count_idx_ty ks) (tbl_has_keys ks).

Definition count_fold_of (e : expr) : option (list string * expr) :=
  match e with
  | EFold l _ _ _ (ETernop OInsert _ kx _) =>
      let ks := match kx with
                | EAccess _ a => [a]
                | ERecord fs => List.map fst fs
                | _ => nil
                end in
      if expr_eqb e (count_fold ks l) && names_nodup ks then Some (ks, l) else None
  | _ => None
  end.

Definition count_aux_of (ks : list string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match count_fold_of ti with
      | Some (ks', EVar h') =>
          if names_eqb ks ks' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored count index of the rows l on ks, if the context has one *)
Fixpoint count_aux (ictx : list invariant) (ks : list string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match count_aux_of ks l i with
                 | Some aux => Some aux
                 | None => count_aux ictx ks l
                 end
  end.

Definition count_read_head (ictx : list invariant) (e : expr) : expr :=
  match count_fold_of e with
  | Some (ks, l) => match count_aux ictx ks l with
                    | Some aux => aux
                    | None => e
                    end
  | None => e
  end.

(* A count of the rows with a key, or of all rows *)
Definition count_read_of (e : expr) : option (list string * expr * expr) :=
  match e with
  | EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList l) x p x' _ _) =>
      if String.eqb x x' then option_map (fun '(ks, k) => (ks, l, k)) (key_eq_of x p) else None
  | EACFold AGCount (EUnop OBagOfList l) => Some (nil, l, ERecord nil)
  | _ => None
  end.

Definition count_lookup_head (e : expr) : expr :=
  match count_read_of e with
  | Some (ks, l, k) => EOptMatch (EBinop OLookup (count_fold ks l) k) (EAtom (AInt 0)) "_n" (EVar "_n")
  | None => e
  end.

(* Rows with a key removed: the key is gone from the counts on it *)
Definition count_delete_of (e : expr) : option (list string * expr * expr) :=
  match e with
  | EFold (flatmap_filter_list l x (EUnop ONot p) x' _ _) _ _ _ _ =>
      match count_fold_of e, key_eq_of x p with
      | Some (ks, _), Some (ks', k) => if String.eqb x x' && names_eqb ks ks' then Some (ks, l, k) else None
      | _, _ => None
      end
  | _ => None
  end.

Definition count_delete_head (e : expr) : expr :=
  match count_delete_of e with
  | Some (ks, l, k) => EBinop ODelete (count_fold ks l) k
  | None => e
  end.

(* The count of the key of the row r taken down by one, the key dropped at zero *)
Definition count_dec (ks : list string) (d r : expr) : expr :=
  ELet d "_acc"
    (EOptMatch (EBinop OLookup (EVar "_acc") (key_at ks r)) (EVar "_acc") "_n"
       (EIf (EBinop OEq (EVar "_n") (EAtom (AInt 1))) (EBinop ODelete (EVar "_acc") (key_at ks r))
          (ETernop OInsert (EVar "_acc") (key_at ks r) (EBinop OMinus (EVar "_n") (EAtom (AInt 1)))))).

(* The row with a unique key removed: its key on ks, found by the unique key, counts one fewer *)
Definition count_key_delete_of (e : expr) : option (list string * list string * expr * expr) :=
  match e with
  | EFold (flatmap_filter_list l x (EUnop ONot p) x' _ _) _ _ _ _ =>
      match count_fold_of e, key_eq_of x p with
      | Some (ks, _), Some (kks, k) =>
          if String.eqb x x' && negb (names_eqb ks kks) && negb (names_eqb ks nil) then Some (ks, kks, l, k) else None
      | _, _ => None
      end
  | _ => None
  end.

Definition count_key_delete_head (e : expr) : expr :=
  match count_key_delete_of e with
  | Some (ks, kks, l, k) =>
      EOptMatch (EBinop OLookup (uniq_fold kks l) k) (count_fold ks l) "_r" (count_dec ks (count_fold ks l) (EVar "_r"))
  | None => e
  end.

(* Rows removed from all: the number of rows less the number of those removed *)
Definition count_sub (c : expr) : expr :=
  EOptMatch (EBinop OLookup (EVar "_acc") (ERecord nil)) (EVar "_acc") "_n"
    (EIf (EBinop OEq (EVar "_n") c) (EBinop ODelete (EVar "_acc") (ERecord nil))
       (ETernop OInsert (EVar "_acc") (ERecord nil) (EBinop OMinus (EVar "_n") c))).

Definition count_sub_of (e : expr) : option (expr * string * expr * option type * option type) :=
  match e with
  | EFold (flatmap_filter_list l x (EUnop ONot p) x' t1 t2) _ _ _ _ =>
      match count_fold_of e with
      | Some (nil, _) =>
          if String.eqb x x' && negb (free_immut_in "_acc" (EFlatmap LikeList l x p))
             && negb (free_immut_in "_n" (EFlatmap LikeList l x p))
          then Some (l, x, p, t1, t2) else None
      | _ => None
      end
  | _ => None
  end.

Definition count_sub_head (e : expr) : expr :=
  match count_sub_of e with
  | Some (l, x, p, t1, t2) =>
      ELet (count_fold nil l) "_acc" (count_sub (EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2)))
  | None => e
  end.

Lemma count_fold_of_spec : forall e ks l, count_fold_of e = Some (ks, l) -> e = count_fold ks l /\ NoDup ks.
Proof.
  unfold count_fold_of; intros * H. destruct e; try discriminate. destruct e3; try discriminate. destruct o; try discriminate.
  destruct (_ && _) eqn:E; [ | discriminate ]. injection H as <- <-.
  apply Bool.andb_true_iff in E as [ E1 E2 ]. apply expr_eqb_true in E1. split; [ exact E1 | apply names_nodup_NoDup, E2 ].
Qed.

Lemma count_fold_of_count_fold : forall ks l, NoDup ks -> count_fold_of (count_fold ks l) = Some (ks, l).
Proof.
  intros * H_nd. unfold count_fold_of, count_fold at 1, count_body.
  assert (E_ks : match key_at ks (EVar "_tup") with
                 | EAccess _ a => [a]
                 | ERecord fs => List.map fst fs
                 | _ => nil
                 end = ks).
  1:{ destruct ks as [ | a [ | b ks ] ]; [ reflexivity | reflexivity | ]. cbn [key_at]. rewrite map_map. apply map_id. }
  rewrite E_ks, expr_eqb_refl, (proj2 (names_nodup_NoDup ks) H_nd). reflexivity.
Qed.

Lemma count_aux_spec : forall ictx ks l aux,
    count_aux ictx ks l = Some aux ->
    exists tbl id_path aux_path h,
      In (IndexInv tbl id_path aux_path h (count_fold ks (EVar h))) ictx /\ NoDup ks /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [count_aux]; intros * H; [ discriminate | ].
  destruct (count_aux_of ks l i) eqn:E.
  1:{ injection H as <-. unfold count_aux_of in E. destruct i; try discriminate.
      destruct (count_fold_of to_idx) as [ [ ks' [ ] ] | ] eqn:E_f; try discriminate.
      destruct (_ && _) eqn:E_c; [ | discriminate ]. injection E as <-.
      repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
      lazymatch goal with H : names_eqb _ _ = true |- _ => apply names_eqb_eq in H; subst end.
      lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
      lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst end.
      apply count_fold_of_spec in E_f as [ -> H_nd ]. do 4 eexists; split; [ left; reflexivity | auto ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & H_in & H_rest).
      do 4 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Lemma count_read_of_spec : forall e ks l k,
    count_read_of e = Some (ks, l, k) ->
    (exists x t1 t2, e = EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList l) x (EBinop OEq (key_at ks (EVar x)) k) x t1 t2)
                     /\ free_immut_in x k = false /\ NoDup ks /\ ks <> nil)
    \/ (e = EACFold AGCount (EUnop OBagOfList l) /\ ks = nil /\ k = ERecord nil).
Proof.
  unfold count_read_of; intros * H. destruct e; try discriminate. destruct ag; try discriminate.
  destruct e; try discriminate.
  1:{ destruct o; try discriminate. injection H as <- <- <-. right; auto. }
  repeat (destruct_match_hyp; try discriminate).
  lazymatch goal with H : option_map _ ?o = Some _ |- _ => destruct o as [ [ ks' k' ] | ] eqn:E_k; [ | discriminate ] end.
  cbn [option_map] in H. injection H as <- <- <-.
  lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  apply key_eq_of_spec in E_k as (-> & H_k & H_nd & H_ne). left. eauto 7.
Qed.

Lemma count_delete_of_spec : forall e ks l k,
    count_delete_of e = Some (ks, l, k) ->
    exists x t1 t2, e = count_fold ks (flatmap_filter_list l x (EUnop ONot (EBinop OEq (key_at ks (EVar x)) k)) x t1 t2) /\
                      free_immut_in x k = false /\ NoDup ks /\ ks <> nil.
Proof.
  unfold count_delete_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  repeat lazymatch goal with H : count_fold_of _ = Some _ |- _ => apply count_fold_of_spec in H as [ ? ? ] end.
  repeat lazymatch goal with H : key_eq_of _ _ = Some _ |- _ => apply key_eq_of_spec in H as (? & ? & ? & ?) end.
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  lazymatch goal with H : names_eqb _ _ = true |- _ => apply names_eqb_eq in H; subst end.
  lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  injection H as <- <- <-. subst.
  lazymatch goal with |- exists _ _ _, EFold (flatmap_filter_list _ ?x _ _ ?t1 ?t2) _ _ _ _ = _ /\ _ =>
    exists x, t1, t2 end.
  split; [ unfold count_fold in *; congruence | auto ].
Qed.

Lemma count_key_delete_of_spec : forall e ks kks l k,
    count_key_delete_of e = Some (ks, kks, l, k) ->
    exists x t1 t2, e = count_fold ks (flatmap_filter_list l x (EUnop ONot (EBinop OEq (key_at kks (EVar x)) k)) x t1 t2) /\
                      free_immut_in x k = false /\ NoDup ks /\ NoDup kks /\ kks <> nil /\ ks <> nil.
Proof.
  unfold count_key_delete_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  repeat lazymatch goal with H : count_fold_of _ = Some _ |- _ => apply count_fold_of_spec in H as [ ? ? ] end.
  repeat lazymatch goal with H : key_eq_of _ _ = Some _ |- _ => apply key_eq_of_spec in H as (? & ? & ? & ?) end.
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  injection H as <- <- <- <-. subst.
  lazymatch goal with H : negb (names_eqb ?a nil) = true |- _ => assert (a <> nil) by (intros ->; discriminate H) end.
  lazymatch goal with |- exists _ _ _, EFold (flatmap_filter_list _ ?x _ _ ?t1 ?t2) _ _ _ _ = _ /\ _ =>
    exists x, t1, t2 end.
  split; [ unfold count_fold in *; congruence | auto ].
Qed.

Lemma count_sub_of_spec : forall e l x p t1 t2,
    count_sub_of e = Some (l, x, p, t1, t2) ->
    e = count_fold nil (flatmap_filter_list l x (EUnop ONot p) x t1 t2) /\
      free_immut_in "_acc" (EFlatmap LikeList l x p) = false /\ free_immut_in "_n" (EFlatmap LikeList l x p) = false.
Proof.
  unfold count_sub_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  repeat lazymatch goal with H : count_fold_of _ = Some _ |- _ => apply count_fold_of_spec in H as [ ? ? ] end.
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
  lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  injection H as <- <- <- <- <-. subst.
  split; [ unfold count_fold in *; congruence | auto ].
Qed.

(* The counts as values *)
Definition count_step (ks : list string) (v : value) (d : list (value * value)) : list (value * value) :=
  dict_insert (row_key_on ks v)
    (apply_int_binop Z.add (match dict_lookup (row_key_on ks v) d with Some w => w | None => VInt 0 end) (VInt 1)) d.

Definition count_of (ks : list string) (rows : list value) : list (value * value) := fold_right (count_step ks) nil rows.

Definition nkey (ks : list string) (k : value) (rows : list value) : nat :=
  List.length (filter (fun v => value_eqb (row_key_on ks v) k) rows).

Definition count_opt (n : nat) : option value := if Nat.eqb n 0 then None else Some (VInt (Z.of_nat n)).

Lemma count_of_lookup : forall ks k rows, dict_lookup k (count_of ks rows) = count_opt (nkey ks k rows).
Proof.
  intros ks k. induction rows as [ | v rows IH ]; [ reflexivity | ].
  unfold count_of, nkey in *; cbn [fold_right filter]; fold (count_of ks rows) in *. unfold count_step.
  destruct (value_eqb (row_key_on ks v) k) eqn:E.
  1:{ apply value_eqb_eq in E. rewrite E, dict_lookup_insert_same, IH. cbn [List.length].
      unfold count_opt. destruct (List.length _) as [ | n ]; cbn [Nat.eqb apply_int_binop]; [ reflexivity | ].
      do 3 f_equal. lia. }
  1:{ rewrite dict_lookup_insert_diff, IH; [ reflexivity | ].
      intros ->. rewrite value_eqb_refl in E. discriminate. }
Qed.

Lemma count_of_wf : forall ks rows, dict_wf (count_of ks rows).
Proof.
  induction rows as [ | v rows IH ]; [ exact I | ]. apply dict_insert_preserve_dict_wf, IH.
Qed.

Lemma count_of_ext : forall ks rows d, dict_wf d -> (forall k, dict_lookup k d = count_opt (nkey ks k rows)) -> d = count_of ks rows.
Proof.
  intros * H_wf H. apply dict_wf_lookup_ext; [ exact H_wf | apply count_of_wf | ]. intros k. rewrite H, count_of_lookup. reflexivity.
Qed.

Lemma nkey_split : forall ks b (f : value -> bool) rows,
    nkey ks b rows = (nkey ks b (filter f rows) + nkey ks b (filter (fun v => negb (f v)) rows))%nat.
Proof.
  unfold nkey. induction rows as [ | v rows IH ]; [ reflexivity | ]. cbn [filter].
  destruct (f v); cbn [negb filter]; destruct (value_eqb (row_key_on ks v) b); cbn [List.length]; rewrite IH; lia.
Qed.

Lemma nkey_nil : forall b rows, nkey nil b rows = if value_eqb (VRecord nil) b then List.length rows else 0%nat.
Proof.
  unfold nkey. intros. destruct (value_eqb (VRecord nil) b) eqn:E.
  1:{ induction rows as [ | v rows IH ]; [ reflexivity | ]. cbn [filter List.length].
      change (row_key_on nil v) with (VRecord nil). rewrite E. cbn [List.length]. rewrite IH. reflexivity. }
  1:{ induction rows as [ | v rows IH ]; [ reflexivity | ]. cbn [filter].
      change (row_key_on nil v) with (VRecord nil). rewrite E. exact IH. }
Qed.

Lemma filter_none_neg : forall (f : value -> bool) rows, filter f rows = nil -> filter (fun v => negb (f v)) rows = rows.
Proof.
  induction rows as [ | v rows IH ]; cbn [filter]; intros H; [ reflexivity | ].
  destruct (f v); [ discriminate | ]. cbn [negb]. rewrite IH by exact H. reflexivity.
Qed.

Lemma length_count_fold : forall L : list value,
    fold_right (fun _ : value => apply_int_binop Z.add (VInt 1)) (VInt 0) L = VInt (Z.of_nat (List.length L)).
Proof.
  induction L as [ | v L IH ]; [ reflexivity | ]. cbn [fold_right List.length]. rewrite IH. cbn [apply_int_binop].
  f_equal. lia.
Qed.

Lemma nkey_filter_out : forall ks b K rows,
    nkey ks b (filter (fun v => negb (value_eqb (row_key_on ks v) K)) rows) = if value_eqb b K then 0%nat else nkey ks b rows.
Proof.
  unfold nkey. intros. induction rows as [ | v rows IH ]; cbn [filter]; [ destruct (value_eqb b K); reflexivity | ].
  destruct (value_eqb (row_key_on ks v) K) eqn:E1; cbn [negb filter];
    destruct (value_eqb (row_key_on ks v) b) eqn:E2; cbn [List.length]; rewrite IH;
    destruct (value_eqb b K) eqn:E3; try reflexivity;
    repeat lazymatch goal with H : value_eqb _ _ = true |- _ => apply value_eqb_eq in H end; subst;
    rewrite ?value_eqb_refl in *; try discriminate.
Qed.

Lemma nkey_pos : forall ks r rows, In r rows -> (0 < nkey ks (row_key_on ks r) rows)%nat.
Proof.
  unfold nkey. intros * H. destruct (filter (fun v => value_eqb (row_key_on ks v) (row_key_on ks r)) rows) eqn:E.
  1:{ exfalso. assert (H_in : In r (filter (fun v => value_eqb (row_key_on ks v) (row_key_on ks r)) rows))
        by (apply filter_In; split; [ exact H | apply value_eqb_refl ]). rewrite E in H_in. destruct H_in. }
  cbn [List.length]. lia.
Qed.

Lemma length_filter_split : forall (f : value -> bool) rows,
    List.length rows = (List.length (filter f rows) + List.length (filter (fun v => negb (f v)) rows))%nat.
Proof.
  induction rows as [ | v rows IH ]; [ reflexivity | ]. cbn [filter List.length].
  destruct (f v); cbn [negb List.length]; lia.
Qed.

Lemma free_key_at : forall y x ks, y <> x -> free_immut_in y (key_at ks (EVar x)) = false.
Proof.
  intros * H. apply String.eqb_neq in H. destruct ks as [ | a [ | b ks ] ]; cbn [key_at free_immut_in]; [ reflexivity | exact H | ].
  generalize (a :: b :: ks). induction l as [ | c l IH ]; cbn [List.map existsb free_immut_in]; [ reflexivity | ].
  rewrite H, IH. reflexivity.
Qed.

Lemma count_fold_free : forall y ks l, y <> "_tup" -> y <> "_acc" ->
                                       free_immut_in y (count_fold ks l) = free_immut_in y l.
Proof.
  intros * H1 H2. unfold count_fold, count_body. cbn [free_immut_in].
  rewrite !free_key_at by assumption. apply String.eqb_neq in H1, H2. rewrite H1, H2.
  destruct (String.eqb y "_n"); cbn [negb andb orb]; rewrite ?Bool.orb_false_r; reflexivity.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_count_fold : forall (store env : locals) ks l,
      interp_expr store env (count_fold ks l) =
        match interp_expr store env l with
        | VList rows => VDict (count_of ks rows)
        | _ => VUnit
        end.
  Proof.
    intros. unfold count_fold. rewrite interp_EFold.
    destruct (interp_expr store env l) as [ | | | | rows | | | | | ]; try reflexivity.
    change (interp_expr store env (EAtom (AEmptyDict Unranged None))) with (VDict nil).
    induction rows as [ | v rows IH ]; [ reflexivity | ]. cbn [fold_right]. rewrite IH.
    unfold count_body. cbn [interp_expr interp_ternop interp_binop interp_atom].
    rewrite (interp_key_at _ _ "_tup" ks v) by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    unfold get_local. rewrite map.get_put_same.
    change (count_of ks (v :: rows)) with (count_step ks v (count_of ks rows)). unfold count_step.
    destruct (dict_lookup (row_key_on ks v) (count_of ks rows)); cbv beta iota; [ rewrite map.get_put_same | ]; reflexivity.
  Qed.

  Lemma interp_count_bag : forall (store env : locals) e b,
      interp_expr store env e = VBag b ->
      interp_expr store env (EACFold AGCount e) = VInt (Z.of_nat (List.length (bag_to_list b))).
  Proof.
    intros * E. cbn [interp_expr interp_aggr]. rewrite E. apply length_count_fold.
  Qed.

  Lemma key_at_nil_ty : forall (Gstore G : tenv) x, type_of Gstore G (key_at nil (EVar x)) (TRecord nil).
  Proof.
    intros. cbn [key_at List.map].
    apply TyERecord with (tl := nil); [ reflexivity | constructor | apply Permutation_refl | constructor | constructor ].
  Qed.

  Lemma key_at_nil_ty_inv : forall (Gstore G : tenv) x t, type_of Gstore G (key_at nil (EVar x)) t -> t = TRecord nil.
  Proof.
    intros * H. cbn [key_at List.map] in H. inversion H; subst.
    lazymatch goal with H : List.map fst nil = List.map fst ?tl |- _ => destruct tl; [ | discriminate ] end.
    lazymatch goal with H : Permutation nil _ |- _ => apply Permutation_nil in H; subst end. reflexivity.
  Qed.

  Lemma keys_in_key_ok : forall rt ks, keys_in rt ks = true -> ks <> nil -> key_ok rt ks.
  Proof.
    unfold keys_in, key_ok; intros * H H_ne. apply Bool.andb_true_iff in H as [ H_nd H_in ].
    split; [ exact H_ne | split; [ apply names_nodup_NoDup, H_nd | ] ].
    apply Forall_forall. intros a H_a. rewrite forallb_forall in H_in. apply inb_true_iff, H_in, H_a.
  Qed.

  Lemma count_key_ty : forall (Gstore : tenv) rt ks,
      type_wf (TRecord rt) -> keys_in rt ks = true ->
      type_wf (key_ty rt ks) /\
        forall G : tenv, map.get G "_tup" = Some (TRecord rt) -> type_of Gstore G (key_at ks (EVar "_tup")) (key_ty rt ks).
  Proof.
    intros * H_wf H_k. destruct ks as [ | a ks ].
    1:{ split; [ repeat constructor | intros; apply key_at_nil_ty ]. }
    pose proof (keys_in_key_ok _ _ H_k ltac:(discriminate)) as H_ok.
    split; [ apply key_ty_wf; assumption | intros; apply key_at_ty; assumption ].
  Qed.

  Lemma count_fold_ty : forall (Gstore Genv : tenv) ks l tr kt,
      type_of Gstore Genv l (TList tr) -> type_wf tr -> type_wf kt ->
      (forall G : tenv, map.get G "_tup" = Some tr -> type_of Gstore G (key_at ks (EVar "_tup")) kt) ->
      type_of Gstore Genv (count_fold ks l) (count_ty kt).
  Proof.
    intros * H_l H_tr H_kt H_k. unfold count_fold, count_body, count_ty.
    apply TyEFold with (t1 := tr); [ exact H_l | apply TyEAtom; constructor; [ exact H_kt | constructor ] | ].
    assert (H_kG : type_of Gstore (map.put (map.put Genv "_tup" tr) "_acc" (TDict Unranged kt TInt)) (key_at ks (EVar "_tup")) kt)
      by (apply H_k; rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    apply TyETernop with (t1 := TDict Unranged kt TInt) (t2 := kt) (t3 := TInt);
      [ constructor | constructor; apply map.get_put_same | exact H_kG | ].
    apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | repeat constructor ].
    apply TyEOptMatch with (t1 := TInt).
    1: apply TyEBinop with (t1 := TDict Unranged kt TInt) (t2 := kt); [ constructor | constructor; apply map.get_put_same | exact H_kG ].
    1: repeat constructor.
    1: constructor; apply map.get_put_same.
  Qed.

  Lemma count_fold_ty_inv : forall (Gstore Genv : tenv) ks l t,
      type_of Gstore Genv (count_fold ks l) t ->
      exists tr kt, type_of Gstore Genv l (TList tr) /\ t = count_ty kt /\
                      type_of Gstore (map.put (map.put Genv "_tup" tr) "_acc" t) (key_at ks (EVar "_tup")) kt.
  Proof.
    intros * H. unfold count_fold, count_body in H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (ETernop OInsert _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_ternop OInsert _ _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EAtom (AEmptyDict _ _)) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_atom (AEmptyDict _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OPlus _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OPlus _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ l (TList ?tr) |- _ => exists tr end.
    lazymatch goal with H : type_of _ _ (key_at ks (EVar "_tup")) ?kt |- _ => exists kt end.
    split; [ assumption | split; [ reflexivity | assumption ] ].
  Qed.

  Lemma key_at_tup_det : forall (S1 S2 G1 G2 : tenv) ks tr kt1 kt2,
      NoDup ks -> map.get G1 "_tup" = Some tr -> map.get G2 "_tup" = Some tr ->
      type_of S1 G1 (key_at ks (EVar "_tup")) kt1 -> type_of S2 G2 (key_at ks (EVar "_tup")) kt2 -> kt1 = kt2.
  Proof.
    intros * H_nd H1 H2 H_k1 H_k2. destruct ks as [ | a ks ].
    1: rewrite (key_at_nil_ty_inv _ _ _ _ H_k1), (key_at_nil_ty_inv _ _ _ _ H_k2); reflexivity.
    destruct (key_at_var_record S1 G1 "_tup" (a :: ks) kt1 ltac:(discriminate) H_k1) as [ rt H_rt ].
    rewrite H1 in H_rt. injection H_rt as ->.
    destruct (key_at_ty_inv S1 G1 "_tup" rt (a :: ks) kt1 H1 H_nd ltac:(discriminate) H_k1) as [ _ -> ].
    destruct (key_at_ty_inv S2 G2 "_tup" rt (a :: ks) kt2 H2 H_nd ltac:(discriminate) H_k2) as [ _ -> ].
    reflexivity.
  Qed.

  #[global] Instance count_idx_ok (ks : list string) : ok (count_idx ks).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty count_idx].
    intros t H_wf H_is.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    cbn [tbl_has_keys] in H_is. cbn [count_idx_ty]. inversion H_wf; subst.
    destruct (count_key_ty map.empty rt ks ltac:(assumption) H_is) as [ H_kt H_k ].
    apply count_fold_ty with (tr := TRecord rt); [ constructor; apply map.get_put_same | assumption | exact H_kt | exact H_k ].
  Qed.

  Lemma count_aux_correct : forall (Gstore Genv : tenv) ictx ks l aux t,
      Forall (inv_wf Gstore) ictx -> count_aux ictx ks l = Some aux ->
      type_of Gstore Genv (count_fold ks l) t ->
      type_of Gstore Genv aux t /\
        forall (store env : locals), holds_all store ictx -> interp_expr store env aux = interp_expr store env (count_fold ks l).
  Proof.
    intros * H_ictx H_aux H_e.
    apply count_aux_spec in H_aux as (tbl & id_path & aux_path & h & H_in & H_nd & -> & ->).
    destruct (count_fold_ty_inv _ _ _ _ _ H_e) as (tr & kt & H_l & -> & H_k).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (count_fold_ty_inv _ _ _ _ _ H_t) as (tr' & kt' & H_h & -> & H_k').
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => injection H as <- end.
        replace kt with kt'; [ exact H_aux | ].
        eapply key_at_tup_det with (ks := ks) (tr := tr); [ exact H_nd | | | exact H_k' | exact H_k ];
          rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity. }
    1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), !interp_count_fold.
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition count_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := count_read_head ictx.

  Theorem count_read_rule_sound : expr_rule_ictx_sound (locals := locals) count_read_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, count_read_rule, count_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (count_fold_of e) as [ [ ks l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (count_aux ictx ks l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        apply count_fold_of_spec in E_f as [ -> _ ].
        eapply count_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (count_fold_of e) as [ [ ks l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (count_aux ictx ks l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        apply count_fold_of_spec in E_f as [ -> _ ].
        eapply count_aux_correct in E_aux as [ _ E ]; [ apply E; exact H_h | eassumption | eassumption ]. }
  Qed.

  Lemma interp_ERecord_nil : forall (store env : locals), interp_expr store env (ERecord nil) = VRecord nil.
  Proof. reflexivity. Qed.

  Theorem count_lookup_head_sound : expr_rule_sound (locals := locals) count_lookup_head.
  Proof.
    unfold expr_rule_sound, count_lookup_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (count_read_of e) as [ [ [ ks l ] k ] | ] eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply count_read_of_spec in E as [ (x & t1 & t2 & -> & H_k & H_nd & H_ne) | (-> & -> & ->) ].
    1:{ inversion H_e; subst.
        lazymatch goal with H : type_of_aggr AGCount _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EFlatmap LikeBag _ _ _) _ |- _ => apply filter_bag_ty_inv in H as (tr & E_tr & H_l & H_p) end.
        injection E_tr as <-.
        destruct (key_eq_ty_inv _ _ _ _ _ _ H_nd H_ne H_k H_p) as (rt & -> & H_ok & H_kt).
        pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        split.
        1:{ apply TyEOptMatch with (t1 := TInt); [ | repeat constructor | constructor; apply map.get_put_same ].
            apply TyEBinop with (t1 := count_ty (key_ty rt ks)) (t2 := key_ty rt ks); [ constructor | | exact H_kt ].
            apply count_fold_ty with (tr := TRecord rt); [ exact H_l | assumption | apply key_ty_wf; assumption | ].
            intros; apply key_at_ty; assumption. }
        intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | rows | | | | | ] eqn:E_l; inversion H_v; subst.
        set (K := interp_expr store env k).
        rewrite (interp_count_bag store env _ (list_to_bag (filter (fun v => value_eqb (row_key_on ks v) K) rows))).
        2:{ apply interp_filter_bag_in; [ exact E_l | intros v _; apply interp_key_eq; exact H_k ]. }
        change (interp_expr store env (EOptMatch ?a ?n ?y ?b))
          with (match interp_expr store env a with
                | VOption None => interp_expr store env n
                | VOption (Some v) => interp_expr store (map.put env y v) b
                | _ => VUnit
                end).
        change (interp_expr store env (EBinop OLookup ?a ?b)) with (interp_binop OLookup (interp_expr store env a) (interp_expr store env b)).
        rewrite interp_count_fold, E_l. fold K. cbn [interp_binop].
        rewrite count_of_lookup, (Permutation_length (list_to_bag_to_list_Permutation _)). unfold count_opt, nkey.
        destruct (List.length _); [ reflexivity | ].
        cbn [Nat.eqb interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
    1:{ inversion H_e; subst.
        lazymatch goal with H : type_of_aggr AGCount _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EUnop OBagOfList l) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of_unop OBagOfList _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ l (TList _) |- _ => rename H into H_l end.
        pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        split.
        1:{ apply TyEOptMatch with (t1 := TInt); [ | repeat constructor | constructor; apply map.get_put_same ].
            apply TyEBinop with (t1 := count_ty (TRecord nil)) (t2 := TRecord nil); [ constructor | | exact (key_at_nil_ty Gstore Genv "_tup") ].
            apply count_fold_ty with (tr := t1); [ exact H_l | assumption | repeat constructor | intros; apply key_at_nil_ty ]. }
        intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | rows | | | | | ] eqn:E_l; inversion H_v; subst.
        rewrite (interp_count_bag store env _ (list_to_bag rows)) by (cbn [interp_expr interp_unop]; rewrite E_l; reflexivity).
        change (interp_expr store env (EOptMatch ?a ?n ?y ?b))
          with (match interp_expr store env a with
                | VOption None => interp_expr store env n
                | VOption (Some v) => interp_expr store (map.put env y v) b
                | _ => VUnit
                end).
        change (interp_expr store env (EBinop OLookup ?a ?b)) with (interp_binop OLookup (interp_expr store env a) (interp_expr store env b)).
        rewrite interp_count_fold, E_l, interp_ERecord_nil. cbn [interp_binop].
        rewrite count_of_lookup, nkey_nil, value_eqb_refl, (Permutation_length (list_to_bag_to_list_Permutation _)).
        unfold count_opt. destruct (List.length rows); [ reflexivity | ].
        cbn [Nat.eqb interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition has_count_for (ictx : list invariant) (e : expr) : bool :=
    match count_read_of e with
    | Some (ks, l, _) => match count_aux ictx ks l with Some _ => true | None => false end
    | None => false
    end.

  Definition count_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if has_count_for ictx e then count_lookup_head e else e.

  Theorem count_lookup_rule_sound : expr_rule_ictx_sound (locals := locals) count_lookup_rule.
  Proof.
    apply (gated_expr_rule_ictx_sound (fun ictx _ e => has_count_for ictx e)). exact count_lookup_head_sound.
  Qed.

  Lemma count_filter_ty : forall (Gstore Genv : tenv) ks l x p t1 t2 t,
      type_of Gstore Genv (count_fold ks (flatmap_filter_list l x (EUnop ONot p) x t1 t2)) t ->
      exists tr kt, t = count_ty kt /\ type_of Gstore Genv l (TList tr) /\ type_of Gstore (map.put Genv x tr) p TBool /\
                      type_of Gstore (map.put (map.put Genv "_tup" tr) "_acc" t) (key_at ks (EVar "_tup")) kt.
  Proof.
    intros * H. destruct (count_fold_ty_inv _ _ _ _ _ H) as (tr0 & kt & H_f & -> & H_k).
    apply filter_ty_inv in H_f as (tr & E_tr & H_l & H_p). injection E_tr as <-.
    inversion H_p; subst. lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    exists tr0, kt. auto.
  Qed.

  Lemma interp_neg_key_filter : forall (store env : locals) l x ks k t1 t2 rows,
      free_immut_in x k = false -> interp_expr store env l = VList rows ->
      interp_expr store env (flatmap_filter_list l x (EUnop ONot (EBinop OEq (key_at ks (EVar x)) k)) x t1 t2)
      = VList (filter (fun v => negb (value_eqb (row_key_on ks v) (interp_expr store env k))) rows).
  Proof.
    intros * H_k E_l. apply interp_filter_list_in; [ exact E_l | ]. intros v _.
    change (interp_expr store (map.put env x v) (EUnop ONot ?e)) with (interp_unop ONot (interp_expr store (map.put env x v) e)).
    rewrite interp_key_eq by exact H_k. reflexivity.
  Qed.

  Theorem count_delete_head_sound : expr_rule_sound (locals := locals) count_delete_head.
  Proof.
    unfold expr_rule_sound, count_delete_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (count_delete_of e) as [ [ [ ks l ] k ] | ] eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply count_delete_of_spec in E as (x & t1 & t2 & -> & H_k & H_nd & H_ne).
    destruct (count_filter_ty _ _ _ _ _ _ _ _ _ H_e) as (tr & kt & -> & H_l & H_p & H_key).
    destruct (key_eq_ty_inv _ _ _ _ _ _ H_nd H_ne H_k H_p) as (rt & -> & H_ok & H_kt).
    assert (H_tup : map.get (map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (count_ty kt)) "_tup" = Some (TRecord rt))
      by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    destruct (key_at_ty_inv _ _ _ _ _ _ H_tup H_nd H_ne H_key) as [ _ -> ].
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEBinop with (t1 := count_ty (key_ty rt ks)) (t2 := key_ty rt ks); [ constructor | | exact H_kt ].
        apply count_fold_ty with (tr := TRecord rt); [ exact H_l | assumption | apply key_ty_wf; assumption | ].
        intros; apply key_at_ty; assumption. }
    intros store env H_str H_env.
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
    destruct (interp_expr store env l) as [ | | | | rows | | | | | ] eqn:E_l; inversion H_v; subst.
    change (interp_expr store env (EBinop ODelete ?a ?b)) with (interp_binop ODelete (interp_expr store env a) (interp_expr store env b)).
    rewrite !interp_count_fold, E_l, (interp_neg_key_filter _ _ _ _ _ _ _ _ rows H_k E_l). cbn [interp_binop]. f_equal.
    apply count_of_ext; [ apply dict_delete_preserve_dict_wf, count_of_wf | ]. intros b.
    rewrite nkey_filter_out. destruct (value_eqb b (interp_expr store env k)) eqn:E_b.
    1:{ apply value_eqb_eq in E_b. subst b. apply dict_lookup_delete_same, count_of_wf. }
    1:{ rewrite dict_lookup_delete_diff, count_of_lookup; [ reflexivity | ].
        intros ->. rewrite value_eqb_refl in E_b. discriminate. }
  Qed.

  Definition count_delete_rule (_ : list invariant) (_ : tenv) : expr -> expr := count_delete_head.

  Definition count_key_delete_ok (ictx : list invariant) (e : expr) : bool :=
    match count_key_delete_of e with
    | Some (_, kks, l, _) => has_key ictx kks l && negb (free_immut_in "_r" l)
    | None => false
    end.

  Definition count_key_delete_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if count_key_delete_ok ictx e then count_key_delete_head e else e.

  Theorem count_key_delete_rule_sound : expr_rule_ictx_sound (locals := locals) count_key_delete_rule.
  Proof.
    apply (gated_ictx_expr_rule_ictx_sound (fun ictx _ e => count_key_delete_ok ictx e)).
    unfold count_key_delete_ok, count_key_delete_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (count_key_delete_of e) as [ [ [ [ ks kks ] l ] k ] | ] eqn:E; [ | discriminate ].
    apply Bool.andb_true_iff in H_ok as [ H_key H_rl ]. apply Bool.negb_true_iff in H_rl.
    apply count_key_delete_of_spec in E as (x & t1 & t2 & -> & H_k & H_nd & H_nd' & H_ne' & H_ne).
    destruct (count_filter_ty _ _ _ _ _ _ _ _ _ H_e) as (tr & kt & -> & H_l & H_p & H_kk).
    destruct (key_eq_ty_inv _ _ _ _ _ _ H_nd' H_ne' H_k H_p) as (rt & -> & H_ok' & H_kt).
    assert (H_tup : map.get (map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (count_ty kt)) "_tup" = Some (TRecord rt))
      by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    destruct (key_at_ty_inv _ _ _ _ _ _ H_tup H_nd H_ne H_kk) as [ H_ok -> ].
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    assert (H_cf : type_of Gstore Genv (count_fold ks l) (count_ty (key_ty rt ks))).
    1:{ apply count_fold_ty with (tr := TRecord rt); [ exact H_l | assumption | apply key_ty_wf; assumption | ].
        intros; apply key_at_ty; assumption. }
    assert (H_cf_r : free_immut_in "_r" (count_fold ks l) = false)
      by (rewrite count_fold_free by discriminate; exact H_rl).
    split.
    1:{ apply TyEOptMatch with (t1 := TRecord rt); [ | exact H_cf | ].
        1:{ apply TyEBinop with (t1 := uniq_ty (key_ty rt kks) rt) (t2 := key_ty rt kks); [ constructor | | exact H_kt ].
            apply uniq_fold_ty; assumption. }
        unfold count_dec. apply TyELet with (t1 := count_ty (key_ty rt ks)).
        1: apply not_free_immut_put_ty2; assumption.
        apply TyEOptMatch with (t1 := TInt).
        1: apply TyEBinop with (t1 := count_ty (key_ty rt ks)) (t2 := key_ty rt ks);
             [ constructor | constructor; apply map.get_put_same | apply key_at_ty; [ get_var | assumption ] ].
        1: constructor; apply map.get_put_same.
        apply TyEIf.
        1: apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | constructor; apply map.get_put_same | repeat constructor ].
        1: apply TyEBinop with (t1 := count_ty (key_ty rt ks)) (t2 := key_ty rt ks);
             [ constructor | constructor; get_var | apply key_at_ty; [ get_var | assumption ] ].
        apply TyETernop with (t1 := count_ty (key_ty rt ks)) (t2 := key_ty rt ks) (t3 := TInt);
          [ constructor | constructor; get_var | apply key_at_ty; [ get_var | assumption ] | ].
        apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | constructor; apply map.get_put_same | repeat constructor ]. }
    intros store env H_h H_str H_env.
    destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_rows & H_rnd).
    set (K := interp_expr store env k).
    rewrite interp_count_fold, (interp_neg_key_filter _ _ _ _ _ _ _ _ rows H_k E_rows). fold K.
    change (interp_expr store env (EOptMatch ?a ?n ?y ?b))
      with (match interp_expr store env a with
            | VOption None => interp_expr store env n
            | VOption (Some v) => interp_expr store (map.put env y v) b
            | _ => VUnit
            end).
    change (interp_expr store env (EBinop OLookup ?a ?b)) with (interp_binop OLookup (interp_expr store env a) (interp_expr store env b)).
    rewrite (interp_uniq_fold_of _ kks l store env (uniq_fold_of_uniq_fold kks l H_nd' H_ne')), E_rows. fold K.
    cbn [uniq_of interp_binop].
    pose proof (uniq_lookup_filter kks K rows H_rnd) as E_f.
    destruct (dict_lookup K (uniq_entries kks rows)) as [ r0 | ] eqn:E_r0.
    2:{ rewrite interp_count_fold, E_rows, (filter_none_neg _ _ E_f). reflexivity. }
    apply uniq_lookup_Some in E_r0 as [ H_r0 _ ].
    unfold count_dec.
    change (interp_expr store ?E (ELet ?a ?y ?b)) with (interp_expr store (map.put E y (interp_expr store E a)) b).
    rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_cf_r), interp_count_fold, E_rows.
    set (D := count_of ks rows).
    set (a0 := row_key_on ks r0).
    assert (E_a0 : forall E, map.get E "_r" = Some r0 -> interp_expr store E (key_at ks (EVar "_r")) = a0)
      by (intros; apply interp_key_at; assumption).
    cbn [interp_expr interp_binop]. unfold get_local at 1. rewrite map.get_put_same.
    rewrite E_a0 by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    pose proof (nkey_pos ks r0 rows H_r0) as H_pos. fold a0 in H_pos.
    unfold D at 1. rewrite count_of_lookup. unfold count_opt.
    destruct (nkey ks a0 rows) as [ | n ] eqn:E_n; [ lia | ]. cbn [Nat.eqb].
    cbn [interp_expr interp_binop interp_ternop interp_atom]. unfold get_local.
    repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ].
    rewrite !E_a0 by (repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ]; reflexivity).
    assert (E_split : forall b, nkey ks b (filter (fun v => negb (value_eqb (row_key_on kks v) K)) rows)
                                = (nkey ks b rows - (if value_eqb a0 b then 1 else 0))%nat).
    1:{ intros b. rewrite (nkey_split ks b (fun v => value_eqb (row_key_on kks v) K) rows), E_f.
        unfold nkey at 2. cbn [filter]. fold a0. destruct (value_eqb a0 b); cbn [List.length]; lia. }
    destruct (value_eqb (VInt (Z.of_nat (S n))) (VInt 1)) eqn:E_1.
    1:{ apply value_eqb_eq in E_1. injection E_1 as E_1. assert (n = 0%nat) by lia. subst n.
        f_equal. apply count_of_ext; [ apply dict_delete_preserve_dict_wf, count_of_wf | ]. intros b.
        rewrite E_split. destruct (value_eqb a0 b) eqn:E_b.
        1:{ apply value_eqb_eq in E_b. subst b. rewrite E_n, dict_lookup_delete_same by apply count_of_wf. reflexivity. }
        1:{ rewrite dict_lookup_delete_diff by (intros ->; rewrite value_eqb_refl in E_b; discriminate).
            unfold D. rewrite count_of_lookup, Nat.sub_0_r. reflexivity. } }
    1:{ assert (H_n : n <> 0%nat) by (intros ->; rewrite value_eqb_refl in E_1; discriminate).
        f_equal. apply count_of_ext; [ apply dict_insert_preserve_dict_wf, count_of_wf | ]. intros b.
        rewrite E_split. destruct (value_eqb a0 b) eqn:E_b.
        1:{ apply value_eqb_eq in E_b. subst b. rewrite E_n, dict_lookup_insert_same. unfold count_opt.
            destruct (S n - 1)%nat eqn:E_m; [ lia | ]. cbn [Nat.eqb apply_int_binop]. do 3 f_equal. lia. }
        1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E_b; discriminate).
            unfold D. rewrite count_of_lookup, Nat.sub_0_r. reflexivity. } }
  Qed.

  Lemma filter_atoms_ty : forall (Gstore Genv : tenv) l x p t1 t2 tr,
      type_of Gstore Genv (flatmap_filter_list l x p x t1 t2) (TList tr) ->
      type_of_atom (ANil t1) (TList tr) /\ type_of_atom (ANil t2) (TList tr).
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    rewrite map.get_put_same in *. lazymatch goal with H : Some _ = Some _ |- _ => injection H as -> end.
    repeat lazymatch goal with H : type_of _ _ (EAtom _) _ |- _ => inversion H; subst; clear H end.
    split; assumption.
  Qed.

  Lemma nil_bag_ty : forall o t, type_of_atom (ANil o) (TList t) -> type_of_atom (AEmptyBag o) (TBag t).
  Proof.
    intros * H. inversion H; subst; constructor; assumption.
  Qed.

  Lemma free_count_of_filter : forall y l x p t1 t2,
      free_immut_in y (EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2)) =
        free_immut_in y (EFlatmap LikeList l x p).
  Proof.
    intros. cbn [free_immut_in]. destruct (String.eqb y x); cbn [negb andb orb]; rewrite ?Bool.orb_false_r; reflexivity.
  Qed.

  Theorem count_sub_head_sound : expr_rule_sound (locals := locals) count_sub_head.
  Proof.
    unfold expr_rule_sound, count_sub_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (count_sub_of e) as [ [ [ [ [ l x ] p ] t1 ] t2 ] | ] eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply count_sub_of_spec in E as (-> & H_acc & H_n).
    destruct (count_fold_ty_inv _ _ _ _ _ H_e) as (tr0 & kt & H_f & -> & H_key).
    apply key_at_nil_ty_inv in H_key. subst kt.
    destruct (filter_atoms_ty _ _ _ _ _ _ _ _ H_f) as [ H_a1 H_a2 ].
    apply filter_ty_inv in H_f as (tr & E_tr & H_l & H_p). injection E_tr as <-.
    inversion H_p; subst. lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ p TBool |- _ => rename H into H_q end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    set (c := EACFold AGCount (flatmap_filter_bag (EUnop OBagOfList l) x p x t1 t2)).
    assert (H_c : type_of Gstore Genv c TInt).
    1:{ apply TyEACFold with (t1 := tr0); [ constructor | ].
        apply TyEFlatmap_Bag with (t1 := tr0); [ apply TyEUnop with (t1 := TList tr0); [ constructor | exact H_l ] | ].
        apply TyEIf; [ exact H_q | | apply TyEAtom, nil_bag_ty; exact H_a2 ].
        apply TyEBinop with (t1 := TBag tr0) (t2 := tr0);
          [ constructor | apply TyEAtom, nil_bag_ty; exact H_a1 | constructor; apply map.get_put_same ]. }
    assert (H_c_acc : free_immut_in "_acc" c = false) by (unfold c; rewrite free_count_of_filter; exact H_acc).
    assert (H_c_n : free_immut_in "_n" c = false) by (unfold c; rewrite free_count_of_filter; exact H_n).
    split.
    1:{ apply TyELet with (t1 := count_ty (TRecord nil)).
        1: apply count_fold_ty with (tr := tr0); [ exact H_l | assumption | repeat constructor | intros; apply key_at_nil_ty ].
        unfold count_sub. apply TyEOptMatch with (t1 := TInt).
        1: apply TyEBinop with (t1 := count_ty (TRecord nil)) (t2 := TRecord nil);
             [ constructor | constructor; apply map.get_put_same | exact (key_at_nil_ty Gstore _ "_tup") ].
        1: constructor; apply map.get_put_same.
        assert (H_c' : type_of Gstore (map.put (map.put Genv "_acc" (count_ty (TRecord nil))) "_n" TInt) c TInt)
          by (do 2 (apply not_free_immut_put_ty2; [ assumption | ]); exact H_c).
        apply TyEIf.
        1: apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | constructor; apply map.get_put_same | exact H_c' ].
        1: apply TyEBinop with (t1 := count_ty (TRecord nil)) (t2 := TRecord nil);
             [ constructor | constructor; get_var | exact (key_at_nil_ty Gstore _ "_tup") ].
        apply TyETernop with (t1 := count_ty (TRecord nil)) (t2 := TRecord nil) (t3 := TInt);
          [ constructor | constructor; get_var | exact (key_at_nil_ty Gstore _ "_tup") | ].
        apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | constructor; apply map.get_put_same | exact H_c' ]. }
    intros store env H_str H_env.
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
    destruct (interp_expr store env l) as [ | | | | rows | | | | | ] eqn:E_l; inversion H_v; subst.
    lazymatch goal with H : Forall _ rows |- _ => rename H into H_rows end.
    set (P := fun v => match interp_expr store (map.put env x v) p with VBool b => b | _ => false end).
    assert (H_P : forall v, In v rows -> interp_expr store (map.put env x v) p = VBool (P v)).
    1:{ intros v H_in. unfold P. rewrite Forall_forall in H_rows.
        lazymatch goal with H : type_wf tr0 |- _ => rename H into H_trw end.
        pose proof (type_sound _ _ _ _ H_q H_Gs (tenv_wf_step _ _ H_Ge H_trw x) _ _ H_str
                      (locals_wf_step _ _ H_env x _ _ (H_rows v H_in))) as H_t.
        inversion H_t as [ | b E_b | | | | | | | | | ]. reflexivity. }
    assert (E_c : interp_expr store env c = VInt (Z.of_nat (List.length (filter P rows)))).
    1:{ unfold c. rewrite (interp_count_bag store env _ (list_to_bag (filter P rows))).
        1: rewrite (Permutation_length (list_to_bag_to_list_Permutation _)); reflexivity.
        apply interp_filter_bag_in; [ exact E_l | exact H_P ]. }
    rewrite interp_count_fold.
    rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (P v)) rows E_l).
    2:{ intros v H_in. change (interp_expr store (map.put env x v) (EUnop ONot ?e)) with (interp_unop ONot (interp_expr store (map.put env x v) e)).
        rewrite H_P by exact H_in. reflexivity. }
    change (interp_expr store env (ELet ?a ?y ?b)) with (interp_expr store (map.put env y (interp_expr store env a)) b).
    rewrite interp_count_fold, E_l.
    set (D := count_of nil rows).
    unfold count_sub. fold c.
    change (interp_expr store ?E (EOptMatch ?a ?n ?y ?b))
      with (match interp_expr store E a with
            | VOption None => interp_expr store E n
            | VOption (Some v) => interp_expr store (map.put E y v) b
            | _ => VUnit
            end).
    replace (interp_expr store (map.put env "_acc" (VDict D)) (EBinop OLookup (EVar "_acc") (ERecord nil)))
      with (VOption (dict_lookup (VRecord nil) D))
      by (cbn [interp_expr interp_binop]; unfold get_local; rewrite map.get_put_same; reflexivity).
    assert (H_split := length_filter_split P rows).
    unfold D at 1. rewrite count_of_lookup, nkey_nil, value_eqb_refl. unfold count_opt.
    destruct (List.length rows) as [ | m ] eqn:E_len.
    1:{ destruct rows; [ | discriminate ]. cbn [Nat.eqb interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
    cbn [Nat.eqb].
    cbn [interp_expr interp_binop interp_ternop]. unfold get_local.
    repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ].
    rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_c_n), <- (not_free_immut_put_sem _ _ _ _ _ H_c_acc), E_c.
    destruct (value_eqb (VInt (Z.of_nat (S m))) (VInt (Z.of_nat (List.length (filter P rows))))) eqn:E_eq.
    1:{ apply value_eqb_eq in E_eq. injection E_eq as E_eq.
        f_equal. apply count_of_ext; [ apply dict_delete_preserve_dict_wf, count_of_wf | ]. intros b.
        rewrite nkey_nil. destruct (value_eqb (VRecord nil) b) eqn:E_b.
        1:{ apply value_eqb_eq in E_b. rewrite <- E_b, dict_lookup_delete_same by apply count_of_wf.
            unfold count_opt. replace (List.length (filter (fun v => negb (P v)) rows)) with 0%nat by lia. reflexivity. }
        1:{ rewrite dict_lookup_delete_diff by (intros ->; rewrite value_eqb_refl in E_b; discriminate).
            unfold D. rewrite count_of_lookup, nkey_nil, E_b. reflexivity. } }
    1:{ f_equal. apply count_of_ext; [ apply dict_insert_preserve_dict_wf, count_of_wf | ]. intros b.
        assert (H_ne : List.length (filter P rows) <> S m) by (intros E'; rewrite E' in E_eq; rewrite value_eqb_refl in E_eq; discriminate).
        rewrite nkey_nil. destruct (value_eqb (VRecord nil) b) eqn:E_b.
        1:{ apply value_eqb_eq in E_b. rewrite <- E_b, dict_lookup_insert_same. unfold count_opt.
            destruct (List.length (filter (fun v => negb (P v)) rows)) eqn:E_k; [ lia | ].
            cbn [Nat.eqb apply_int_binop]. do 3 f_equal. lia. }
        1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E_b; discriminate).
            unfold D. rewrite count_of_lookup, nkey_nil, E_b. reflexivity. } }
  Qed.

  Definition count_sub_rule (_ : list invariant) (_ : tenv) : expr -> expr := count_sub_head.
End WithMap.
