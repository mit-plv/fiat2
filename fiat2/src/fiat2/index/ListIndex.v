Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.TransfUtils fiat2.Invariant fiat2.index.IndexInterface fiat2.index.IndexUtils
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A dictionary index on one attribute, from each key to the list of the rows with that key, in the order
   of the table, so that a read observing the order of the rows with a key is served by a lookup *)

Definition list_body (attr tup acc b : string) (tb : option type) : expr :=
  ETernop OInsert (EVar acc) (EAccess (EVar tup) attr)
    (EBinop OCons (EVar tup)
       (EOptMatch (EBinop OLookup (EVar acc) (EAccess (EVar tup) attr)) (EAtom (ANil tb)) b (EVar b))).

Definition list_fold (attr : string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (list_body attr "_tup" "_acc" "_b" None).

Definition list_ty (kt : type) (rt : list (string * type)) : type := TDict Unranged kt (TList (TRecord rt)).

Definition list_idx_ty (attr : string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => list_ty (get_attr_type rt attr) rt
  | _ => TUnit
  end.

Definition list_idx (attr : string) : IndexInterface.index :=
  IndexInterface.mk "_h" (list_fold attr (EVar "_h")) (list_idx_ty attr) (tbl_has_attr attr).

(* Each row the delete drops is taken out of its bucket, and an emptied bucket out of the index *)
Definition list_remove_body (attr tup acc b : string) : expr :=
  EOptMatch (EBinop OLookup (EVar acc) (EAccess (EVar tup) attr)) (EVar acc) b
    (ELet (flatmap_filter_list (EVar b) "_y" (EUnop ONot (EBinop OEq (EVar "_y") (EVar tup))) "_y" None None) b
       (EIf (EBinop OEq (EAtom (ANil None)) (EVar b)) (EBinop ODelete (EVar acc) (EAccess (EVar tup) attr))
          (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar b)))).

Definition list_body_attr (d : expr) (tup acc : string) (body : expr) : option string :=
  match d, body with
  | EAtom (AEmptyDict Unranged _),
    ETernop OInsert (EVar acc1) (EAccess (EVar tup1) attr)
      (EBinop OCons (EVar tup2)
         (EOptMatch (EBinop OLookup (EVar acc2) (EAccess (EVar tup3) attr')) (EAtom (ANil _)) b (EVar b'))) =>
      if negb (String.eqb tup acc) && forallb (String.eqb tup) [tup1; tup2; tup3]
         && forallb (String.eqb acc) [acc1; acc2] && String.eqb b b' && String.eqb attr attr'
      then Some attr else None
  | _, _ => None
  end.

Definition list_fold_of (e : expr) : option (string * expr) :=
  match e with
  | EFold l d tup acc body => option_map (fun attr => (attr, l)) (list_body_attr d tup acc body)
  | _ => None
  end.

Definition list_delete_of (e : expr) : option (string * expr * expr) :=
  match list_fold_of e with
  | Some (attr, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x1) attr') k)) x2 _ _) =>
      if String.eqb attr attr' && String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k)
      then Some (attr, l, k) else None
  | _ => None
  end.

Definition list_delete_head (e : expr) : expr :=
  match list_delete_of e with
  | Some (attr, l, k) => EBinop ODelete (list_fold attr l) k
  | None => e
  end.

Definition list_remove_of (e : expr) : option (string * expr * string * expr * option type * option type) :=
  match list_fold_of e with
  | Some (attr, flatmap_filter_list l x (EUnop ONot p) x' t1 t2) =>
      if String.eqb x x' then Some (attr, l, x, p, t1, t2) else None
  | _ => None
  end.

Definition list_remove_head (served : expr -> string -> expr -> bool) (e : expr) : expr :=
  match list_remove_of e with
  | Some (attr, l, x, p, t1, t2) =>
      EFold (rows_where served l x p t1 t2) (list_fold attr l) "_tup" "_acc" (list_remove_body attr "_tup" "_acc" "_b")
  | None => e
  end.

Definition list_bucket (attr : string) (l k : expr) : expr :=
  EOptMatch (EBinop OLookup (list_fold attr l) k) (EAtom (ANil None)) "_b" (EVar "_b").

Definition list_aux_of (attr : string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match list_fold_of ti with
      | Some (attr', EVar h') =>
          if String.eqb attr attr' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored list index of the rows l on attr, if the context has one *)
Fixpoint list_aux (ictx : list invariant) (attr : string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match list_aux_of attr l i with
                 | Some aux => Some aux
                 | None => list_aux ictx attr l
                 end
  end.

Definition has_list (ictx : list invariant) (attr : string) (l : expr) : bool :=
  match list_aux ictx attr l with
  | Some _ => true
  | None => false
  end.

(* An equality filter of a list, or of its bag, read from the bucket of a stored list index *)
Definition list_lookup_head (ictx : list invariant) (e : expr) : expr :=
  match eq_filter_list_of e with
  | Some (attr, l, k) => if has_list ictx attr l then list_bucket attr l k else e
  | None =>
      match eq_filter_of e with
      | Some (attr, l, k) => if has_list ictx attr l then EUnop OBagOfList (list_bucket attr l k) else e
      | None => e
      end
  end.

Definition list_read_head (ictx : list invariant) (e : expr) : expr :=
  match list_fold_of e with
  | Some (attr, l) => match list_aux ictx attr l with
                      | Some aux => aux
                      | None => e
                      end
  | None => e
  end.

Definition lbucket (k : value) (d : list (value * value)) : value :=
  match dict_lookup k d with
  | Some b => b
  | None => VList nil
  end.

Definition list_step (kf : value -> value) (v acc : value) : value :=
  match acc with
  | VDict d => VDict (dict_insert (kf v) (interp_binop OCons v (lbucket (kf v) d)) d)
  | _ => VUnit
  end.

Definition list_of (kf : value -> value) (v : value) : value :=
  match v with
  | VList l => fold_right (list_step kf) (VDict nil) l
  | _ => VUnit
  end.

Definition drop (v b : value) : value :=
  match b with
  | VList l => VList (filter (fun w => negb (value_eqb w v)) l)
  | _ => VUnit
  end.

Definition list_remove_step (kf : value -> value) (v acc : value) : value :=
  match acc with
  | VDict d =>
      match dict_lookup (kf v) d with
      | Some b =>
          if value_eqb (VList nil) (drop v b) then VDict (dict_delete (kf v) d)
          else VDict (dict_insert (kf v) (drop v b) d)
      | None => acc
      end
  | _ => VUnit
  end.

Definition opt_list (vs : list value) : option value :=
  match vs with
  | nil => None
  | _ => Some (VList vs)
  end.

Definition keyed (kf : value -> value) (d : list (value * value)) (l : list value) : Prop :=
  dict_wf d /\ forall k, dict_lookup k d = opt_list (filter (fun v => value_eqb (kf v) k) l).

Lemma filter_filter_ext : forall (f g h : value -> bool) l,
    (forall v, In v l -> g v && f v = h v) -> filter f (filter g l) = filter h l.
Proof.
  induction l as [ | v l IH ]; intros H; cbn [filter]; [ reflexivity | ].
  pose proof (H v (or_introl eq_refl)) as E.
  assert (IH' : filter f (filter g l) = filter h l) by (apply IH; intros; apply H; right; assumption).
  destruct (g v); cbn [andb filter] in *; rewrite <- E, ?IH'; [ destruct (f v); rewrite ?IH'; reflexivity | reflexivity ].
Qed.

Lemma value_eqb_sym : forall a b, value_eqb a b = value_eqb b a.
Proof.
  intros. destruct (value_eqb a b) eqn:E; symmetry.
  1: apply value_eqb_eq in E; subst; apply value_eqb_refl.
  1: destruct (value_eqb b a) eqn:E'; [ apply value_eqb_eq in E'; subst; rewrite value_eqb_refl in E | ]; congruence.
Qed.

Lemma keyed_nil : forall kf, keyed kf nil nil.
Proof.
  split; [ exact I | reflexivity ].
Qed.

Lemma lbucket_keyed : forall kf d l k,
    keyed kf d l -> lbucket k d = VList (filter (fun v => value_eqb (kf v) k) l).
Proof.
  intros * [ _ H ]. unfold lbucket. rewrite H. destruct (filter _ l); reflexivity.
Qed.

Lemma list_step_keyed : forall kf v d l,
    keyed kf d l -> exists d', list_step kf v (VDict d) = VDict d' /\ keyed kf d' (v :: l).
Proof.
  intros * H. cbn [list_step]. rewrite (lbucket_keyed _ _ _ _ H). cbn [interp_binop].
  destruct H as [ H_wf H_lk ].
  eexists; split; [ reflexivity | split; [ apply dict_insert_preserve_dict_wf; exact H_wf | ] ].
  intros k. cbn [filter]. destruct (value_eqb (kf v) k) eqn:E.
  1: apply value_eqb_eq in E; subst k; rewrite dict_lookup_insert_same; reflexivity.
  rewrite dict_lookup_insert_diff; [ exact (H_lk k) | ].
  intros ->. rewrite value_eqb_refl in E; discriminate.
Qed.

Lemma fold_list_step_keyed : forall kf l, exists d, fold_right (list_step kf) (VDict nil) l = VDict d /\ keyed kf d l.
Proof.
  induction l as [ | v l (d & E & H) ]; cbn [fold_right].
  1: exists nil; split; [ reflexivity | apply keyed_nil ].
  rewrite E. apply list_step_keyed; exact H.
Qed.

Lemma keyed_ext : forall kf d1 d2 l1 l2,
    keyed kf d1 l1 -> keyed kf d2 l2 ->
    (forall k, filter (fun v => value_eqb (kf v) k) l1 = filter (fun v => value_eqb (kf v) k) l2) -> d1 = d2.
Proof.
  intros * [ H_wf1 H_lk1 ] [ H_wf2 H_lk2 ] H. apply dict_wf_lookup_ext; [ exact H_wf1 | exact H_wf2 | ].
  intros k. rewrite H_lk1, H_lk2, H. reflexivity.
Qed.

Lemma list_of_delete : forall kf l k,
    list_of kf (VList (filter (fun v => negb (value_eqb (kf v) k)) l))
    = match list_of kf (VList l) with
      | VDict d => VDict (dict_delete k d)
      | _ => VUnit
      end.
Proof.
  intros. cbn [list_of].
  destruct (fold_list_step_keyed kf l) as (d & -> & H).
  destruct (fold_list_step_keyed kf (filter (fun v => negb (value_eqb (kf v) k)) l)) as (d' & -> & H').
  f_equal. apply (keyed_ext kf _ _ (filter (fun v => negb (value_eqb (kf v) k)) l) (filter (fun v => negb (value_eqb (kf v) k)) l));
    [ exact H' | | reflexivity ].
  1:{ destruct H as [ H_wf H_lk ]. split; [ apply dict_delete_preserve_dict_wf; exact H_wf | ].
      intros k'. destruct (value_eqb k k') eqn:E.
      1:{ apply value_eqb_eq in E; subst k'. rewrite dict_lookup_delete_same by exact H_wf.
          rewrite (filter_filter_ext _ _ (fun _ => false)); [ | intros v _; destruct (value_eqb (kf v) k); reflexivity ].
          rewrite filter_false. reflexivity. }
      1:{ rewrite dict_lookup_delete_diff, H_lk by (intros ->; rewrite value_eqb_refl in E; discriminate).
          f_equal. symmetry. apply filter_filter_ext. intros v _.
          destruct (value_eqb (kf v) k') eqn:E'; [ | apply Bool.andb_false_r ].
          apply value_eqb_eq in E'. rewrite E', value_eqb_sym, E. reflexivity. } }
Qed.

Lemma filter_drop_comm : forall (kf : value -> value) v k l,
    filter (fun w => value_eqb (kf w) k) (filter (fun w => negb (value_eqb w v)) l)
    = filter (fun w => negb (value_eqb w v)) (filter (fun w => value_eqb (kf w) k) l).
Proof.
  intros. rewrite !(filter_filter_ext _ _ (fun w => negb (value_eqb w v) && value_eqb (kf w) k)); [ reflexivity | | ].
  1: intros; apply Bool.andb_comm.
  1: reflexivity.
Qed.

Lemma filter_drop_other : forall (kf : value -> value) v k l,
    kf v <> k -> filter (fun w => negb (value_eqb w v)) (filter (fun w => value_eqb (kf w) k) l)
                 = filter (fun w => value_eqb (kf w) k) l.
Proof.
  intros * H_ne. induction l as [ | w l IH ]; cbn [filter]; [ reflexivity | ].
  destruct (value_eqb (kf w) k) eqn:E; [ | exact IH ]. cbn [filter].
  destruct (value_eqb w v) eqn:E'; cbn [negb]; [ | rewrite IH; reflexivity ].
  apply value_eqb_eq in E', E. subst. contradiction.
Qed.

Lemma list_remove_step_keyed : forall kf v d l,
    keyed kf d l ->
    exists d', list_remove_step kf v (VDict d) = VDict d' /\ keyed kf d' (filter (fun w => negb (value_eqb w v)) l).
Proof.
  intros * H. pose proof H as [ H_wf H_lk ]. cbn [list_remove_step].
  assert (H_other : forall k, kf v <> k ->
                    dict_lookup k d = opt_list (filter (fun w => value_eqb (kf w) k) (filter (fun w => negb (value_eqb w v)) l))).
  1: intros k H_ne; rewrite H_lk, filter_drop_comm, filter_drop_other by exact H_ne; reflexivity.
  rewrite H_lk. destruct (filter (fun w => value_eqb (kf w) (kf v)) l) as [ | w F ] eqn:E_F.
  1:{ eexists; split; [ reflexivity | split; [ exact H_wf | ] ].
      intros k. destruct (value_eqb (kf v) k) eqn:E.
      1:{ apply value_eqb_eq in E; subst k. rewrite H_lk, filter_drop_comm, E_F. reflexivity. }
      1: apply H_other; intros <-; rewrite value_eqb_refl in E; discriminate. }
  cbn [opt_list drop].
  set (F' := filter (fun w0 => negb (value_eqb w0 v)) (w :: F)).
  assert (E_F' : filter (fun w0 => value_eqb (kf w0) (kf v)) (filter (fun w0 => negb (value_eqb w0 v)) l) = F')
    by (rewrite filter_drop_comm, E_F; reflexivity).
  destruct (value_eqb (VList nil) (VList F')) eqn:E_nil.
  1:{ apply value_eqb_eq in E_nil. injection E_nil as E_nil.
      eexists; split; [ reflexivity | split; [ apply dict_delete_preserve_dict_wf; exact H_wf | ] ].
      intros k. destruct (value_eqb (kf v) k) eqn:E.
      1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_delete_same by exact H_wf.
          rewrite E_F', <- E_nil. reflexivity. }
      1:{ rewrite dict_lookup_delete_diff by (intros ->; rewrite value_eqb_refl in E; discriminate).
          apply H_other; intros <-; rewrite value_eqb_refl in E; discriminate. } }
  1:{ eexists; split; [ reflexivity | split; [ apply dict_insert_preserve_dict_wf; exact H_wf | ] ].
      intros k. destruct (value_eqb (kf v) k) eqn:E.
      1:{ apply value_eqb_eq in E; subst k. rewrite dict_lookup_insert_same, E_F'.
          destruct F' as [ | ? ? ]; [ cbn in E_nil; discriminate | reflexivity ]. }
      1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E; discriminate).
          apply H_other; intros <-; rewrite value_eqb_refl in E; discriminate. } }
Qed.

Lemma fold_list_remove_keyed : forall kf rs d l,
    keyed kf d l ->
    exists d', fold_right (list_remove_step kf) (VDict d) rs = VDict d' /\
                 keyed kf d' (filter (fun w => negb (existsb (value_eqb w) rs)) l).
Proof.
  induction rs as [ | v rs IH ]; intros d l H; cbn [fold_right].
  1: exists d; split; [ reflexivity | ]; rewrite (filter_ext _ (fun _ => true)), filter_true; [ exact H | reflexivity ].
  destruct (IH d l H) as (d1 & -> & H1).
  destruct (list_remove_step_keyed kf v d1 _ H1) as (d2 & -> & H2).
  exists d2; split; [ reflexivity | ].
  rewrite filter_filter_ext with (h := fun w => negb (existsb (value_eqb w) (v :: rs))) in H2; [ exact H2 | ].
  intros w _. cbn [existsb]. rewrite Bool.negb_orb, Bool.andb_comm. reflexivity.
Qed.

Lemma fold_list_remove_filter : forall (kf : value -> value) g l rs,
    Permutation rs (filter g l) ->
    fold_right (list_remove_step kf) (list_of kf (VList l)) rs = list_of kf (VList (filter (fun v => negb (g v)) l)).
Proof.
  intros * H_rs. cbn [list_of].
  destruct (fold_list_step_keyed kf l) as (d & -> & H).
  destruct (fold_list_remove_keyed kf rs d l H) as (d' & -> & H').
  destruct (fold_list_step_keyed kf (filter (fun v => negb (g v)) l)) as (d2 & -> & H2).
  f_equal. eapply keyed_ext; [ exact H' | exact H2 | ]. intros k. f_equal.
  apply filter_ext_in. intros w H_in. f_equal.
  destruct (g w) eqn:E_g.
  1:{ apply existsb_exists. exists w. split; [ | apply value_eqb_refl ].
      eapply Permutation_in; [ apply Permutation_sym, H_rs | apply filter_In; auto ]. }
  1:{ apply Bool.not_true_iff_false. intros H_ex. apply existsb_exists in H_ex as (r & H_r & E_r).
      apply value_eqb_eq in E_r; subst r. eapply Permutation_in in H_r; [ | exact H_rs ].
      apply filter_In in H_r as [ _ E ]. congruence. }
Qed.

Lemma list_of_filter_lookup : forall kf l k,
    match list_of kf (VList l) with
    | VDict d => match dict_lookup k d with Some b => b | None => VList nil end
    | _ => VUnit
    end = VList (filter (fun v => value_eqb (kf v) k) l).
Proof.
  intros. cbn [list_of]. destruct (fold_list_step_keyed kf l) as (d & -> & H).
  exact (lbucket_keyed _ _ _ _ H).
Qed.

Lemma list_fold_of_spec : forall e attr l,
    list_fold_of e = Some (attr, l) ->
    exists a tup acc b tb, e = EFold l (EAtom (AEmptyDict Unranged a)) tup acc (list_body attr tup acc b tb) /\ tup <> acc.
Proof.
  unfold list_fold_of, list_body_attr, option_map; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-.
  repeat lazymatch goal with Hs : Some _ = Some _ |- _ => injection Hs as Hs; subst end.
  cbn [forallb] in *. rewrite !Bool.andb_true_r in *. split_conds.
  do 5 eexists; split; [ reflexivity | assumption ].
Qed.

Lemma list_fold_of_list_fold : forall attr l, list_fold_of (list_fold attr l) = Some (attr, l).
Proof.
  intros. unfold list_fold_of, list_body_attr, list_fold, list_body. cbn [forallb negb option_map].
  rewrite !String.eqb_refl. reflexivity.
Qed.

Lemma list_delete_of_spec : forall e attr l k,
    list_delete_of e = Some (attr, l, k) ->
    exists x t1 t2,
      list_fold_of e = Some (attr, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x) attr) k)) x t1 t2)
      /\ free_immut_in x k = false.
Proof.
  unfold list_delete_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <-. split_conds. eauto.
Qed.

Lemma list_remove_of_spec : forall e attr l x p t1 t2,
    list_remove_of e = Some (attr, l, x, p, t1, t2) ->
    list_fold_of e = Some (attr, flatmap_filter_list l x (EUnop ONot p) x t1 t2).
Proof.
  unfold list_remove_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  rewrite String.eqb_eq in *. injection H as <- <- <- <- <- <-. subst. reflexivity.
Qed.

Lemma list_aux_spec : forall ictx attr l aux,
    list_aux ictx attr l = Some aux ->
    exists tbl id_path aux_path h ti,
      In (IndexInv tbl id_path aux_path h ti) ictx /\ list_fold_of ti = Some (attr, EVar h) /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [list_aux]; intros * H; [ discriminate | ].
  destruct (list_aux_of attr l i) eqn:E.
  1:{ injection H as <-. unfold list_aux_of in E.
      repeat (destruct_match_hyp; try discriminate).
      injection E as <-. split_conds.
      do 5 eexists; split; [ left; reflexivity | ]. eauto. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & ti & H_in & H_rest).
      do 5 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma list_body_ty : forall (Gstore Genv : tenv) attr tup acc b rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      map.get Genv tup = Some (TRecord rt) -> map.get Genv acc = Some (list_ty kt rt) ->
      type_of Gstore Genv (list_body attr tup acc b None) (list_ty kt rt).
  Proof.
    unfold list_body, list_ty; intros * H_wf H_a H_tup H_acc.
    assert (H_k : type_of Gstore Genv (EAccess (EVar tup) attr) kt) by (econstructor; [ constructor; exact H_tup | exact H_a ]).
    apply TyETernop with (t1 := TDict Unranged kt (TList (TRecord rt))) (t2 := kt) (t3 := TList (TRecord rt));
      [ constructor | constructor; exact H_acc | exact H_k | ].
    apply TyEBinop with (t1 := TRecord rt) (t2 := TList (TRecord rt)); [ constructor | constructor; exact H_tup | ].
    apply TyEOptMatch with (t1 := TList (TRecord rt)).
    1: apply TyEBinop with (t1 := TDict Unranged kt (TList (TRecord rt))) (t2 := kt);
         [ constructor | constructor; exact H_acc | exact H_k ].
    1: constructor; constructor; exact H_wf.
    1: constructor; apply map.get_put_same.
  Qed.

  Lemma list_fold_ty : forall (Gstore Genv : tenv) attr l rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      type_of Gstore Genv l (TList (TRecord rt)) ->
      type_of Gstore Genv (list_fold attr l) (list_ty kt rt).
  Proof.
    unfold list_fold; intros * H_wf H_a H_l.
    pose proof (access_record_ty_wf _ _ _ H_wf H_a) as H_kt.
    econstructor; [ exact H_l | constructor; constructor; [ exact H_kt | constructor; exact H_wf ] | ].
    apply list_body_ty; [ exact H_wf | exact H_a | | apply map.get_put_same ].
    rewrite map.get_put_diff by discriminate; apply map.get_put_same.
  Qed.

  #[global] Instance list_idx_ok (attr : string) : ok (list_idx attr).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty list_idx].
    intros t H_wf H_is. unfold tbl_has_attr in H_is.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    rewrite inb_true_iff in H_is. apply In_access_record in H_is as [ kt H_a ].
    inversion H_wf; subst. cbn [list_idx_ty].
    replace (get_attr_type rt attr) with kt by (unfold get_attr_type; rewrite H_a; reflexivity).
    apply list_fold_ty; auto. constructor. apply map.get_put_same.
  Qed.

  Lemma list_fold_of_ty : forall (Gstore Genv : tenv) e attr l t,
      list_fold_of e = Some (attr, l) -> type_of Gstore Genv e t ->
      exists rt kt, type_of Gstore Genv l (TList (TRecord rt)) /\ access_record rt attr = Success kt /\
                      t = list_ty kt rt.
  Proof.
    intros * H_e H_t. apply list_fold_of_spec in H_e as (a & tup & acc & b & tb & -> & H_ne).
    inversion H_t; subst. unfold list_body in *. inv_tys.
    all: do 2 eexists; split; [ eassumption | split; [ eassumption | reflexivity ] ].
  Qed.

  Lemma interp_list_body : forall attr tup acc b tb (store env : locals) v a,
      map.get env tup = Some v -> map.get env acc = Some a ->
      interp_expr store env (list_body attr tup acc b tb) = list_step (row_key attr) v a.
  Proof.
    intros * H_tup H_acc. unfold list_body; cbn [interp_expr]. unfold get_local; rewrite H_tup, H_acc.
    destruct a; try reflexivity. cbn [interp_binop interp_ternop interp_atom].
    unfold list_step, lbucket. destruct (dict_lookup _ l); [ | reflexivity ].
    rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma interp_list_fold_of : forall e attr l (store env : locals),
      list_fold_of e = Some (attr, l) ->
      interp_expr store env e = list_of (row_key attr) (interp_expr store env l).
  Proof.
    intros * H. apply list_fold_of_spec in H as (a & tup & acc & b & tb & -> & H_ne).
    rewrite interp_EFold. destruct (interp_expr store env l); try reflexivity. cbn [list_of].
    change (interp_expr store env (EAtom (AEmptyDict Unranged a))) with (VDict nil).
    apply fold_right_ext; intros v a'. apply interp_list_body.
    1: rewrite map.get_put_diff by congruence; apply map.get_put_same.
    1: apply map.get_put_same.
  Qed.

  Lemma list_remove_body_ty : forall (Gstore Genv : tenv) attr tup acc b rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      b <> tup -> b <> acc -> tup <> "_y" ->
      map.get Genv tup = Some (TRecord rt) -> map.get Genv acc = Some (list_ty kt rt) ->
      type_of Gstore Genv (list_remove_body attr tup acc b) (list_ty kt rt).
  Proof.
    unfold list_remove_body, list_ty; intros * H_wf H_a H_bt H_ba H_ty H_tup H_acc.
    set (G1 := map.put Genv b (TList (TRecord rt))).
    assert (H_tup1 : map.get G1 tup = Some (TRecord rt)) by (unfold G1; rewrite map.get_put_diff by congruence; exact H_tup).
    assert (H_acc1 : map.get G1 acc = Some (TDict Unranged kt (TList (TRecord rt))))
      by (unfold G1; rewrite map.get_put_diff by congruence; exact H_acc).
    assert (H_k : forall G, map.get G tup = Some (TRecord rt) -> type_of Gstore G (EAccess (EVar tup) attr) kt)
      by (intros; econstructor; [ constructor; eassumption | exact H_a ]).
    apply TyEOptMatch with (t1 := TList (TRecord rt)).
    1: apply TyEBinop with (t1 := TDict Unranged kt (TList (TRecord rt))) (t2 := kt);
         [ constructor | constructor; exact H_acc | apply H_k; exact H_tup ].
    1: constructor; exact H_acc.
    apply TyELet with (t1 := TList (TRecord rt)).
    1:{ apply TyEFlatmap_List with (t1 := TRecord rt); [ constructor; apply map.get_put_same | ].
        apply TyEIf.
        1:{ apply TyEUnop with (t1 := TBool); [ constructor | ].
            apply TyEBinop with (t1 := TRecord rt) (t2 := TRecord rt);
              [ constructor | constructor; apply map.get_put_same | constructor ].
            rewrite map.get_put_diff by congruence. exact H_tup1. }
        1: apply TyEBinop with (t1 := TRecord rt) (t2 := TList (TRecord rt));
             [ constructor | constructor; apply map.get_put_same | constructor; constructor; exact H_wf ].
        1: constructor; constructor; exact H_wf. }
    fold G1. unfold G1; rewrite Properties.map.put_put_same; fold G1.
    apply TyEIf.
    1: apply TyEBinop with (t1 := TList (TRecord rt)) (t2 := TList (TRecord rt));
         [ constructor | constructor; constructor; exact H_wf | constructor; apply map.get_put_same ].
    1: apply TyEBinop with (t1 := TDict Unranged kt (TList (TRecord rt))) (t2 := kt);
         [ constructor | constructor; exact H_acc1 | apply H_k; exact H_tup1 ].
    1: apply TyETernop with (t1 := TDict Unranged kt (TList (TRecord rt))) (t2 := kt) (t3 := TList (TRecord rt));
         [ constructor | constructor; exact H_acc1 | apply H_k; exact H_tup1 | constructor; apply map.get_put_same ].
  Qed.

  Lemma interp_list_remove_body : forall attr tup acc b (store env : locals) v a,
      b <> tup -> b <> acc -> tup <> "_y" -> map.get env tup = Some v -> map.get env acc = Some a ->
      interp_expr store env (list_remove_body attr tup acc b) = list_remove_step (row_key attr) v a.
  Proof.
    intros * H_bt H_ba H_ty H_tup H_acc. unfold list_remove_body, list_remove_step.
    assert (H_s : interp_expr store env (EBinop OLookup (EVar acc) (EAccess (EVar tup) attr))
                  = match a with VDict d => VOption (dict_lookup (row_key attr v) d) | _ => VUnit end)
      by (cbn [interp_expr]; unfold get_local; rewrite H_acc, H_tup; destruct a; reflexivity).
    change (interp_expr store env (EOptMatch ?s ?n ?y ?e))
      with (match interp_expr store env s with
            | VOption None => interp_expr store env n
            | VOption (Some w) => interp_expr store (map.put env y w) e
            | _ => VUnit
            end).
    rewrite H_s. destruct a; try reflexivity.
    destruct (dict_lookup (row_key attr v) l) as [ b0 | ];
      [ | cbn [interp_expr]; unfold get_local; rewrite H_acc; reflexivity ].
    change (interp_expr ?st ?en (ELet ?e1 ?y ?e2)) with (interp_expr st (map.put en y (interp_expr st en e1)) e2).
    rewrite (interp_filter_list _ _ _ _ _ _ _ (fun w => negb (value_eqb w v))).
    2:{ intros w. cbn [interp_expr interp_unop interp_binop]. unfold get_local.
        rewrite map.get_put_same, map.get_put_diff, map.get_put_diff, H_tup by congruence. reflexivity. }
    cbn [interp_expr]. unfold get_local. rewrite map.get_put_same, map.get_put_same.
    rewrite Properties.map.put_put_same, !map.get_put_diff by congruence. rewrite H_acc, H_tup.
    cbn [interp_atom interp_binop interp_ternop]. fold (row_key attr v).
    destruct b0; reflexivity.
  Qed.

  Lemma list_aux_correct : forall (Gstore Genv : tenv) ictx attr l aux rt kt,
      Forall (inv_wf Gstore) ictx -> list_aux ictx attr l = Some aux ->
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt attr = Success kt ->
      type_of Gstore Genv aux (list_ty kt rt) /\
        forall (store env : locals), holds_all store ictx ->
                                     interp_expr store env aux = list_of (row_key attr) (interp_expr store env l).
  Proof.
    intros * H_ictx H_aux H_l H_a.
    apply list_aux_spec in H_aux as (tbl & id_path & aux_path & h & ti & H_in & H_ti & -> & ->).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (list_fold_of_ty _ _ _ _ _ _ H_ti H_t) as (rt' & kt' & H_h & H_a' & ->).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
        rewrite H_a in H_a'; inversion H_a'; subst. exact H_aux. }
    1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), (interp_list_fold_of _ _ _ _ _ H_ti).
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Theorem list_delete_head_sound : expr_rule_sound (locals := locals) list_delete_head.
  Proof.
    unfold expr_rule_sound, list_delete_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (list_delete_of e) as [ [ [ attr l ] k ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply list_delete_of_spec in E as (x & t1 & t2 & E_f & H_free).
    destruct (list_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p).
    inversion E_tr; subst. inv_tys.
    lazymatch goal with
    | H : access_record ?r attr = Success _, H' : access_record ?r attr = Success _ |- _ =>
        rewrite H in H'; inversion H'; subst
    end.
    split.
    1:{ pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        econstructor; [ constructor | apply list_fold_ty; eassumption | ].
        eapply not_free_immut_put_ty; eassumption. }
    1:{ intros store env _ _.
        change (interp_expr store env (EBinop ODelete ?a ?b))
          with (interp_binop ODelete (interp_expr store env a) (interp_expr store env b)).
        rewrite (interp_list_fold_of _ _ _ _ _ (list_fold_of_list_fold attr l)), (interp_list_fold_of _ _ _ _ _ E_f).
        rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key attr v) (interp_expr store env k))).
        2:{ intros v.
            transitivity (interp_unop ONot (interp_expr store (map.put env x v) (EBinop OEq (EAccess (EVar x) attr) k)));
              [ reflexivity | rewrite interp_eq_key by exact H_free; reflexivity ]. }
        destruct (interp_expr store env l); try reflexivity.
        rewrite list_of_delete. cbn [list_of].
        destruct (fold_list_step_keyed (row_key attr) l0) as (d0 & -> & _). reflexivity. }
  Qed.

  Theorem list_remove_head_sound : forall served, expr_rule_sound (locals := locals) (list_remove_head served).
  Proof.
    unfold expr_rule_sound, list_remove_head; intros served Gstore Genv e t H_Gs H_Ge H_e.
    destruct (list_remove_of e) as [ [ [ [ [ [ attr l ] x ] p ] t1 ] t2 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply list_remove_of_spec in E as E_f.
    destruct (list_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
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
        1: apply list_fold_ty; assumption.
        1: apply list_remove_body_ty; try assumption; try discriminate.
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
        rewrite (interp_list_fold_of _ _ _ _ _ E_f).
        rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (g v)) vs E_l).
        2:{ intros v H_in. cbn [interp_expr]. rewrite H_g by exact H_in. reflexivity. }
        destruct (interp_rows_where served _ _ _ _ _ t1 t2 _ _ E_l H_g) as (rs & E_rs & H_rs).
        rewrite interp_EFold, E_rs.
        rewrite (interp_list_fold_of _ _ _ _ _ (list_fold_of_list_fold attr l)), E_l.
        rewrite <- (fold_list_remove_filter _ _ _ _ H_rs). apply fold_right_ext; intros v a.
        apply interp_list_remove_body; try discriminate.
        1: rewrite map.get_put_diff by discriminate; apply map.get_put_same.
        1: apply map.get_put_same. }
  Qed.

  Lemma interp_list_bucket : forall attr l k (store env : locals),
      interp_expr store env (list_bucket attr l k) =
        match interp_expr store env l with
        | VList vs => VList (filter (fun v => value_eqb (row_key attr v) (interp_expr store env k)) vs)
        | _ => VUnit
        end.
  Proof.
    intros. unfold list_bucket. cbn [interp_expr].
    rewrite (interp_list_fold_of _ _ _ _ _ (list_fold_of_list_fold attr l)).
    destruct (interp_expr store env l) eqn:E; try reflexivity.
    rewrite <- (list_of_filter_lookup (row_key attr) l0 (interp_expr store env k)). cbn [list_of].
    destruct (fold_list_step_keyed (row_key attr) l0) as (d & -> & _). cbn [interp_binop].
    destruct (dict_lookup _ d); [ | reflexivity ].
    cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity.
  Qed.

  Lemma list_bucket_ty : forall (Gstore Genv : tenv) attr l k rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success kt ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore Genv k kt ->
      type_of Gstore Genv (list_bucket attr l k) (TList (TRecord rt)).
  Proof.
    intros * H_wf H_a H_l H_k. unfold list_bucket.
    pose proof (list_fold_ty Gstore Genv attr l rt kt H_wf H_a H_l) as H_d. unfold list_ty in H_d.
    econstructor; [ econstructor; [ constructor | exact H_d | exact H_k ] | | ].
    1: constructor; constructor; assumption.
    1: constructor; apply map.get_put_same.
  Qed.

  Definition list_lookup_rule (ictx : list invariant) (_ : tenv) : expr -> expr := list_lookup_head ictx.

  Theorem list_lookup_rule_sound : expr_rule_ictx_sound (locals := locals) list_lookup_rule.
  Proof.
    apply dep_expr_rule_ictx_sound. intros ictx.
    unfold expr_rule_sound, list_lookup_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (eq_filter_list_of e) as [ [ [ attr l ] k ] | ] eqn:E_lk.
    1:{ destruct (has_list ictx attr l); [ | split; [ exact H_e | intros; reflexivity ] ].
        destruct (eq_filter_list_ty_inv _ _ _ _ _ _ _ E_lk H_e) as (rt & kt & -> & H_l & H_a & H_k).
        pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        split; [ apply list_bucket_ty with (kt := kt); assumption | ].
        intros store env _ _. rewrite (interp_eq_filter_list _ _ _ _ store env E_lk). apply interp_list_bucket. }
    destruct (eq_filter_of e) as [ [ [ attr l ] k ] | ] eqn:E_b; [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (has_list ictx attr l); [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (eq_filter_ty_inv _ _ _ _ _ _ _ E_b H_e) as (rt & kt & -> & H_l & H_a & H_k).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1: econstructor; [ constructor | apply list_bucket_ty with (kt := kt); assumption ].
    intros store env _ _. rewrite (interp_eq_filter _ _ _ _ store env E_b).
    cbn [interp_expr]. rewrite interp_list_bucket. destruct (interp_expr store env l); reflexivity.
  Qed.

  Definition list_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := list_read_head ictx.

  Theorem list_read_rule_sound : expr_rule_ictx_sound (locals := locals) list_read_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, list_read_rule, list_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (list_fold_of e) as [ [ attr l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (list_aux ictx attr l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        destruct (list_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_l & H_a & ->).
        eapply list_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (list_fold_of e) as [ [ attr l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (list_aux ictx attr l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        destruct (list_fold_of_ty _ _ _ _ _ _ E_f H_e) as (rt & kt & H_l & H_a & ->).
        eapply list_aux_correct in E_aux as [ _ H_aux ]; [ | eassumption .. ].
        rewrite H_aux by exact H_h. symmetry. exact (interp_list_fold_of _ _ _ _ _ E_f). }
  Qed.
End WithMap.
