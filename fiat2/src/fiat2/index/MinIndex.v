Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.FlatmapForms fiat2.index.IndexInterface fiat2.index.IndexUtils
  fiat2.index.DictIndex fiat2.index.RangeIndex.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A min index on an integer attribute: its least value over the rows, or none. An added row is compared with
   it; after any other write it is read off a ranged index on the attribute. *)

Definition least (a : string) (l : expr) : expr :=
  EACIFold AGMin (flatmap_proj_set (EUnop OSetOfList l) "_tup" (EAccess (EVar "_tup") a) None).

Definition has_int (a : string) (t : type) : bool :=
  match t with
  | TList (TRecord rt) => match access_record rt a with Success TInt => true | _ => false end
  | _ => false
  end.

Definition min_idx (a : string) : IndexInterface.index :=
  IndexInterface.mk "_h" (least a (EVar "_h")) (fun _ => TOption TInt) (has_int a).

Definition min_aux_of (a : string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match min_of ti with
      | Some (a', EVar h') =>
          if String.eqb a a' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored min index of the rows l on a, if the context has one *)
Fixpoint min_aux (ictx : list invariant) (a : string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match min_aux_of a l i with
                 | Some aux => Some aux
                 | None => min_aux ictx a l
                 end
  end.

(* An added row *)
Definition min_cons_head (e : expr) : expr :=
  match min_of e with
  | Some (a, EBinop OCons r l) =>
      if free_immut_in "_new" l then e
      else ELet (EAccess r a) "_new"
             (EOptMatch (least a l) (EUnop OSome (EVar "_new")) "_m"
                (EIf (EBinop OLess (EVar "_new") (EVar "_m")) (EUnop OSome (EVar "_new")) (EUnop OSome (EVar "_m"))))
  | _ => e
  end.

(* Whether the rows l have a value of a below hi *)
Definition some_below (a : string) (l hi : expr) : expr :=
  EOptMatch (least a l) (EAtom (ABool false)) "_m" (EBinop OLess (EVar "_m") hi).

Definition below_of (x : string) (p : expr) : option (string * expr) :=
  match range_of x p with
  | Some (a, None, Some hi) => if free_immut_in "_m" hi then None else Some (a, hi)
  | _ => None
  end.

(* No row is below a bound that the least value is not below *)
Definition min_skip_of (e : expr) : option (string * expr * expr * option type) :=
  match e with
  | flatmap_filter_bag (EUnop OBagOfList l) x p x' _ t =>
      if String.eqb x x' then option_map (fun '(a, hi) => (a, l, hi, t)) (below_of x p) else None
  | _ => None
  end.

Definition min_skip_head (e : expr) : expr :=
  match min_skip_of e with
  | Some (a, l, hi, t) => EIf (some_below a l hi) e (EAtom (AEmptyBag t))
  | None => e
  end.

Definition has_min (ictx : list invariant) (e : expr) : bool :=
  match min_skip_of e with
  | Some (a, l, _, _) => match min_aux ictx a l with Some _ => true | None => false end
  | None => false
  end.

(* Nor is there a row to delete; before the table tbl has its indexes *)
Definition min_skip_delete (tbl a : string) (c : command) : command :=
  match c with
  | CAssign y (flatmap_filter_list (ELoc y') x (EUnop ONot p) x' _ _) =>
      match below_of x p with
      | Some (a', hi) => if forallb (String.eqb tbl) [y; y'] && String.eqb a a' && String.eqb x x'
                         then CIf (some_below a (ELoc tbl) hi) c CSkip else c
      | None => c
      end
  | _ => c
  end.

Lemma min_of_least : forall a l, min_of (least a l) = Some (a, l).
Proof.
  reflexivity.
Qed.

Lemma min_aux_spec : forall ictx a l aux,
    min_aux ictx a l = Some aux ->
    exists tbl id_path aux_path h ti,
      In (IndexInv tbl id_path aux_path h ti) ictx /\ min_of ti = Some (a, EVar h) /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [min_aux]; intros * H; [ discriminate | ].
  destruct (min_aux_of a l i) eqn:E.
  1:{ injection H as <-. unfold min_aux_of in E. destruct i; try discriminate.
      destruct (min_of to_idx) as [ [ a' [ ] ] | ] eqn:E_m; try discriminate.
      destruct (_ && _) eqn:E_c; [ | discriminate ]. injection E as <-. split_conds.
      do 5 eexists; split; [ left; reflexivity | auto ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & ti & H_in & H_rest).
      do 5 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Lemma below_of_spec : forall x p a hi,
    below_of x p = Some (a, hi) ->
    p = EBinop OLess (EAccess (EVar x) a) hi /\ free_immut_in x hi = false /\ free_immut_in "_m" hi = false.
Proof.
  unfold below_of; intros * H. destruct (range_of x p) as [ [ [ a' [ ] ] [ hi' | ] ] | ] eqn:E; try discriminate.
  destruct (free_immut_in "_m" hi') eqn:E_m; [ discriminate | ]. injection H as <- <-.
  apply range_of_spec in E as (-> & _ & H_hi & _). auto.
Qed.

(* The least value of a over rows *)
Definition least_value (a : string) (vs : list value) : option value :=
  match list_to_set (List.map (row_key a) (list_to_set vs)) with
  | nil => None
  | v :: _ => Some v
  end.

Lemma least_value_spec : forall a vs,
    match least_value a vs with
    | None => vs = nil
    | Some k => (exists v, In v vs /\ row_key a v = k) /\ forall v, In v vs -> is_true (value_leb k (row_key a v))
    end.
Proof.
  intros. unfold least_value.
  assert (H_in : forall k, In k (list_to_set (List.map (row_key a) (list_to_set vs))) <-> exists v, In v vs /\ row_key a v = k).
  1:{ intros. rewrite In_list_to_set, in_map_iff. split; intros (v & H1 & H2); exists v;
      [ apply (proj1 (In_list_to_set _ _)) in H2 | split; [ | apply (proj2 (In_list_to_set _ _)) ] ]; auto. }
  pose proof (list_to_set_SSorted (List.map (row_key a) (list_to_set vs))) as H_s.
  destruct (list_to_set (List.map (row_key a) (list_to_set vs))) as [ | k S ].
  1:{ destruct vs as [ | v vs ]; [ reflexivity | ]. destruct (proj2 (H_in (row_key a v))). exists v; split; [ left | ]; reflexivity. }
  split; [ apply H_in; left; reflexivity | ].
  intros v H_v. destruct (proj2 (H_in (row_key a v))) as [ <- | H_k ]; [ eauto | unfold value_leb, leb_from_compare; rewrite value_compare_refl; reflexivity | ].
  inversion H_s as [ | ? ? _ H_f ]; subst. rewrite Forall_forall in H_f. apply H_f, H_k.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Definition min_read_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    match min_of e with
    | Some (a, l) => match min_aux ictx a l with Some aux => aux | None => e end
    | None => e
    end.

  (* A written table's least value is read off the ranged index that the write leaves *)
  Definition min_write_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if match min_of e with
       | Some (a, EFlatmap LikeList l _ _) => has_dict ictx a l Ranged
       | _ => false
       end
    then min_key_head e else e.

  Definition min_skip_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr := if has_min ictx e then min_skip_head e else e.

  Lemma least_ty : forall (Gstore Genv : tenv) a l rt,
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt a = Success TInt ->
      type_of Gstore Genv (least a l) (TOption TInt).
  Proof.
    intros * H_l H_a. unfold least. apply TyEACIFold with (t1 := TInt); [ constructor | ].
    apply TyEFlatmap_Set with (t1 := TRecord rt).
    1: apply TyEUnop with (t1 := TList (TRecord rt)); [ constructor | exact H_l ].
    apply TyEBinop with (t1 := TSet TInt) (t2 := TInt); [ constructor | repeat constructor | ].
    econstructor; [ constructor; apply map.get_put_same | exact H_a ].
  Qed.

  Lemma min_of_ty : forall (Gstore Genv : tenv) e a l t,
      min_of e = Some (a, l) -> type_of Gstore Genv e t ->
      t = TOption TInt /\ exists rt, type_of Gstore Genv l (TList (TRecord rt)) /\ access_record rt a = Success TInt.
  Proof.
    intros * E H_e. apply min_of_spec in E as (x & t0 & ->).
    inversion H_e; subst.
    lazymatch goal with H : type_of_aci_aggr AGMin _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EFlatmap LikeSet _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EUnop OSetOfList l) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop OSetOfList _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OSetInsert _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OSetInsert _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EAccess _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar x) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ x _) x = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    split; [ reflexivity | eauto ].
  Qed.

  Lemma interp_min_of : forall (store env store' env' : locals) e e' a l l',
      min_of e = Some (a, l) -> min_of e' = Some (a, l') -> interp_expr store env l = interp_expr store' env' l' ->
      interp_expr store env e = interp_expr store' env' e'.
  Proof.
    intros * E E' E_l. apply min_of_spec in E as (x & t & ->), E' as (x' & t' & ->).
    set (f := fun v => match v with
                       | VSet s => VSet (list_to_set (List.map (row_key a) s))
                       | _ => VUnit
                       end).
    assert (H : forall (s e : locals) l x t,
               interp_expr s e (EACIFold AGMin (flatmap_proj_set (EUnop OSetOfList l) x (EAccess (EVar x) a) t)) =
                 let '(zr, op) := interp_aci_aggr AGMin in
                 match f (interp_unop OSetOfList (interp_expr s e l)) with VSet l => fold_right op zr l | _ => VUnit end).
    1:{ intros. change (interp_expr s e (EACIFold AGMin ?b))
          with (let '(zr, op) := interp_aci_aggr AGMin in
                match interp_expr s e b with VSet l => fold_right op zr l | _ => VUnit end).
        rewrite interp_flatmap_proj_set. cbn [interp_expr]. unfold f.
        destruct (interp_unop OSetOfList (interp_expr s e l0)); try reflexivity.
        erewrite map_ext; [ reflexivity | ]. intros. unfold get_local. rewrite map.get_put_same. reflexivity. }
    rewrite !H, E_l. reflexivity.
  Qed.

  Lemma interp_least : forall (store env : locals) a l vs,
      interp_expr store env l = VList vs -> (forall v, In v vs -> exists z, row_key a v = VInt z) ->
      interp_expr store env (least a l) = VOption (least_value a vs).
  Proof.
    intros * E H_int. unfold least, least_value.
    set (S := list_to_set (List.map (row_key a) (list_to_set vs))).
    apply interp_min_sorted.
    1:{ rewrite interp_flatmap_proj_set. cbn [interp_expr interp_unop]. rewrite E. f_equal. unfold S. f_equal.
        apply map_ext. intros v. unfold get_local. rewrite map.get_put_same. reflexivity. }
    1: apply list_to_set_SSorted.
    apply Forall_forall. intros k H_k. unfold S in H_k.
    apply (proj1 (In_list_to_set _ _)), in_map_iff in H_k as (v & <- & H_v).
    apply (proj1 (In_list_to_set _ _)) in H_v. auto.
  Qed.

  #[global] Instance min_idx_ok (a : string) : ok (min_idx a).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty min_idx].
    intros t _ H_is.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    cbn [has_int] in H_is. destruct (access_record rt a) as [ [ ] | ] eqn:E; try discriminate.
    eapply least_ty; [ constructor; apply map.get_put_same | exact E ].
  Qed.

  Theorem min_read_rule_sound : expr_rule_ictx_sound (locals := locals) min_read_rule.
  Proof.
    assert (H : forall ictx (Gstore Genv : tenv) e t,
               tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx -> type_of Gstore Genv e t ->
               type_of Gstore Genv (min_read_rule ictx Gstore e) t /\
                 forall store env : locals, holds_all store ictx ->
                   interp_expr store env (min_read_rule ictx Gstore e) = interp_expr store env e).
    1:{ intros * H_Gs H_Ge H_ictx H_e. unfold min_read_rule.
        destruct (min_of e) as [ [ a l ] | ] eqn:E; [ | split; [ exact H_e | reflexivity ] ].
        destruct (min_aux ictx a l) as [ aux | ] eqn:E_aux; [ | split; [ exact H_e | reflexivity ] ].
        apply min_aux_spec in E_aux as (tbl & id_path & aux_path & h & ti & H_in & E_ti & -> & ->).
        destruct (min_of_ty _ _ _ _ _ _ E H_e) as (-> & rt & H_l & H_a). split.
        1:{ rewrite Forall_forall in H_ictx.
            destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
            destruct (min_of_ty _ _ _ _ _ _ E_ti H_t) as [ -> _ ]. exact H_aux. }
        1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
            rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)).
            eapply interp_min_of; [ exact E_ti | exact E | ].
            cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. } }
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem; intros * H_Gs H_ictx; split; intros; apply (H ictx Gstore Genv e t); assumption.
  Qed.

  Theorem min_write_rule_sound : expr_rule_ictx_sound (locals := locals) min_write_rule.
  Proof.
    apply (gated_expr_rule_ictx_sound (fun ictx _ e => match min_of e with
                                                       | Some (a, EFlatmap LikeList l _ _) => has_dict ictx a l Ranged
                                                       | _ => false
                                                       end)).
    exact min_key_head_sound.
  Qed.

  Lemma least_value_cons : forall a v vs z,
      row_key a v = VInt z -> (forall w, In w vs -> exists z, row_key a w = VInt z) ->
      least_value a (v :: vs) = Some (VInt (match least_value a vs with
                                            | Some (VInt m) => if (z <? m)%Z then z else m
                                            | _ => z
                                            end)).
  Proof.
    intros * E_v H_int.
    pose proof (least_value_spec a (v :: vs)) as H. pose proof (least_value_spec a vs) as H0.
    destruct (least_value a (v :: vs)) as [ k | ]; [ | discriminate ].
    destruct H as [ (w & H_w & E_w) H_le ]. f_equal.
    pose proof (H_le v (or_introl eq_refl)) as H_v. rewrite E_v in H_v.
    destruct (least_value a vs) as [ m | ].
    2:{ subst vs. destruct H_w as [ <- | [] ]. congruence. }
    destruct H0 as [ (u & H_u & <-) H_le0 ].
    destruct (H_int _ H_u) as [ m' E_m ]. rewrite E_m in *.
    pose proof (H_le u (or_intror H_u)) as H_m. rewrite E_m in H_m.
    destruct H_w as [ <- | H_w ].
    1:{ rewrite E_v in E_w. subst k. apply value_leb_int in H_m. destruct (Z.ltb_spec z m'); f_equal; lia. }
    destruct (H_int _ H_w) as [ k' E_k ]. rewrite E_k in E_w. subst k.
    pose proof (H_le0 _ H_w) as H_k. rewrite E_k in H_k.
    apply value_leb_int in H_m, H_v, H_k. destruct (Z.ltb_spec z m'); f_equal; lia.
  Qed.

  Theorem min_cons_head_sound : expr_rule_sound (locals := locals) min_cons_head.
  Proof.
    unfold expr_rule_sound, min_cons_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (min_of e) as [ [ a l0 ] | ] eqn:E; [ | split; [ exact H_e | reflexivity ] ].
    destruct l0 as [ | | | | o r l | | | | | | | | | | | ]; try (split; [ exact H_e | reflexivity ]).
    destruct o; try (split; [ exact H_e | reflexivity ]).
    destruct (free_immut_in "_new" l) eqn:H_free; [ split; [ exact H_e | reflexivity ] | ].
    destruct (min_of_ty _ _ _ _ _ _ E H_e) as (-> & rt & H_rl & H_a).
    assert (H_rl' := H_rl). inversion H_rl'; subst.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ r _ |- _ => rename H into H_r end.
    lazymatch goal with H : type_of _ _ l _ |- _ => rename H into H_l end.
    split.
    1:{ apply TyELet with (t1 := TInt); [ econstructor; [ exact H_r | exact H_a ] | ].
        apply TyEOptMatch with (t1 := TInt).
        1: eapply least_ty; [ apply not_free_immut_put_ty2; eassumption | exact H_a ].
        1: apply TyEUnop with (t1 := TInt); [ constructor | constructor; apply map.get_put_same ].
        assert (H_new : map.get (map.put (map.put Genv "_new" TInt) "_m" TInt) "_new" = Some TInt)
          by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
        apply TyEIf.
        1: apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | constructor; exact H_new | constructor; apply map.get_put_same ].
        all: apply TyEUnop with (t1 := TInt); [ constructor | constructor; first [ exact H_new | apply map.get_put_same ] ]. }
    intros store env H_str H_env.
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
    destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
    assert (E_rl : interp_expr store env (EBinop OCons r l) = VList (interp_expr store env r :: vs))
      by (cbn [interp_expr interp_binop]; rewrite E_l; reflexivity).
    pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_rl H_a E_rl) as H_rows.
    destruct (H_rows _ (or_introl eq_refl)) as [ _ [ z E_z ] ].
    assert (H_int : forall v, In v vs -> exists z, row_key a v = VInt z) by (intros v H_in; apply H_rows; right; exact H_in).
    rewrite (interp_min_of store env store env e (least a (EBinop OCons r l)) a _ _ E (min_of_least _ _) eq_refl).
    rewrite (interp_least _ _ _ _ _ E_rl) by (intros v H_in; apply H_rows; exact H_in).
    rewrite (least_value_cons _ _ _ _ E_z H_int).
    change (interp_expr store env (ELet (EAccess r a) "_new" ?b))
      with (interp_expr store (map.put env "_new" (row_key a (interp_expr store env r))) b).
    rewrite E_z.
    change (interp_expr store ?E (EOptMatch ?c ?n ?y ?b))
      with (match interp_expr store E c with
            | VOption None => interp_expr store E n
            | VOption (Some v) => interp_expr store (map.put E y v) b
            | _ => VUnit
            end).
    rewrite (interp_least _ _ _ _ vs) by (rewrite <- ?(not_free_immut_put_sem _ _ _ _ _ H_free); assumption).
    pose proof (least_value_spec a vs) as H_s.
    destruct (least_value a vs) as [ k | ].
    1:{ destruct H_s as [ (w & H_w & <-) _ ]. destruct (H_int _ H_w) as [ m -> ].
        cbn [interp_expr interp_binop interp_unop]. unfold get_local.
        repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ].
        destruct (z <? m)%Z; reflexivity. }
    1:{ cbn [interp_expr interp_unop]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Lemma below_ty_inv : forall (Gstore Genv : tenv) x a hi tr,
      free_immut_in x hi = false -> type_of Gstore (map.put Genv x tr) (EBinop OLess (EAccess (EVar x) a) hi) TBool ->
      exists rt, tr = TRecord rt /\ access_record rt a = Success TInt /\ type_of Gstore Genv hi TInt.
  Proof.
    intros * H_x H.
    assert (H_b : some_bound None (Some hi)) by (right; discriminate).
    destruct (range_cond_ty_inv Gstore Genv x a None (Some hi) tr I H_x H_b H) as (rt & -> & H_a & _ & H_hi). eauto.
  Qed.

  Lemma some_below_ty : forall (Gstore Genv : tenv) a l hi rt,
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt a = Success TInt ->
      type_of Gstore Genv hi TInt -> free_immut_in "_m" hi = false -> type_of Gstore Genv (some_below a l hi) TBool.
  Proof.
    intros * H_l H_a H_hi H_m. unfold some_below. apply TyEOptMatch with (t1 := TInt).
    1: eapply least_ty; eassumption.
    1: repeat constructor.
    apply TyEBinop with (t1 := TInt) (t2 := TInt);
      [ constructor | constructor; apply map.get_put_same | apply not_free_immut_put_ty2; assumption ].
  Qed.

  (* Where the test fails, no row is below the bound *)
  Lemma interp_some_below : forall (Gstore Genv : tenv) (store env : locals) x a l hi rt vs,
      tenv_wf Gstore -> tenv_wf Genv -> locals_wf Gstore store -> locals_wf Genv env ->
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt a = Success TInt -> type_of Gstore Genv hi TInt ->
      free_immut_in x hi = false -> free_immut_in "_m" hi = false -> interp_expr store env l = VList vs ->
      exists b, interp_expr store env (some_below a l hi) = VBool b /\
                  (b = false -> forall v, In v vs -> interp_expr store (map.put env x v) (EBinop OLess (EAccess (EVar x) a) hi) = VBool false).
  Proof.
    intros * H_Gs H_Ge H_str H_env H_l H_a H_hi H_x H_m E_l.
    pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a E_l) as H_rows.
    pose proof (type_sound _ _ _ _ H_hi H_Gs H_Ge _ _ H_str H_env) as H_h. inversion H_h as [ h E_h | | | | | | | | | | ]. symmetry in E_h.
    unfold some_below.
    change (interp_expr store ?E (EOptMatch ?c ?n ?y ?b))
      with (match interp_expr store E c with
            | VOption None => interp_expr store E n
            | VOption (Some v) => interp_expr store (map.put E y v) b
            | _ => VUnit
            end).
    rewrite (interp_least _ _ _ _ _ E_l) by (intros v H_in; apply H_rows, H_in).
    pose proof (least_value_spec a vs) as H_s. destruct (least_value a vs) as [ k | ].
    2:{ subst vs. exists false. split; [ reflexivity | intros _ v [] ]. }
    destruct H_s as [ (w & H_w & <-) H_le ]. destruct (H_rows _ H_w) as [ _ [ m E_m ] ]. rewrite E_m in *.
    exists (m <? h)%Z. cbn [interp_expr interp_binop]. unfold get_local.
    rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_m), E_h, map.get_put_same. split; [ reflexivity | ].
    intros H_mh v H_v. rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_x), E_h, map.get_put_same.
    destruct (H_rows _ H_v) as [ _ [ z E_z ] ]. pose proof (H_le _ H_v) as H_z. rewrite E_z in H_z. apply value_leb_int in H_z.
    change (match v with VRecord l => record_proj a l | _ => VUnit end) with (row_key a v). rewrite E_z.
    f_equal. apply Z.ltb_ge in H_mh. apply Z.ltb_ge. lia.
  Qed.

  Lemma min_skip_of_spec : forall e a l hi t,
      min_skip_of e = Some (a, l, hi, t) ->
      exists x t1, e = flatmap_filter_bag (EUnop OBagOfList l) x (EBinop OLess (EAccess (EVar x) a) hi) x t1 t /\
                     free_immut_in x hi = false /\ free_immut_in "_m" hi = false.
  Proof.
    unfold min_skip_of, option_map; intros * H. repeat (destruct_match_hyp; try discriminate).
    lazymatch goal with H : below_of _ _ = Some _ |- _ => apply below_of_spec in H as (-> & ? & ?) end.
    injection H as <- <- <- <-. split_conds. eauto 6.
  Qed.

  Theorem min_skip_head_sound : expr_rule_sound (locals := locals) min_skip_head.
  Proof.
    unfold expr_rule_sound, min_skip_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (min_skip_of e) as [ [ [ [ a l ] hi ] t2 ] | ] eqn:E; [ | split; [ exact H_e | reflexivity ] ].
    apply min_skip_of_spec in E as (x & t1 & -> & H_x & H_m).
    destruct (filter_bag_ty_inv _ _ _ _ _ _ _ _ H_e) as (tr & -> & H_l & H_p).
    destruct (below_ty_inv _ _ _ _ _ _ H_x H_p) as (rt & -> & H_a & H_hi).
    split.
    1:{ apply TyEIf; [ eapply some_below_ty; eassumption | exact H_e | ].
        inversion H_e; subst.
        lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EAtom (AEmptyBag t2)) _ |- _ => inversion H; subst; clear H end.
        constructor; assumption. }
    intros store env H_str H_env.
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
    destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
    destruct (interp_some_below _ _ _ _ x _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a H_hi H_x H_m E_l) as (b & E_b & H_b).
    change (interp_expr store env (EIf ?c ?e1 ?e2))
      with (match interp_expr store env c with
            | VBool b => if b then interp_expr store env e1 else interp_expr store env e2
            | _ => VUnit
            end).
    rewrite E_b. destruct b; [ reflexivity | ].
    rewrite (interp_filter_bag_in _ _ _ _ _ _ _ (fun _ => false) vs E_l) by (apply H_b; reflexivity).
    replace (filter (fun _ => false) vs) with (@nil value) by (clear; induction vs; auto). reflexivity.
  Qed.

  Theorem min_skip_rule_sound : expr_rule_ictx_sound (locals := locals) min_skip_rule.
  Proof.
    apply (gated_expr_rule_ictx_sound (fun ictx _ e => has_min ictx e)). exact min_skip_head_sound.
  Qed.

  Theorem min_skip_delete_sound : forall tbl a, pass_ictx_sound (locals := locals) (fun _ _ => min_skip_delete tbl a).
  Proof.
    unfold pass_ictx_sound; intros * H_Gs H_Ge H_ictx H_c.
    assert (H_id : maintains_invs Gstore Genv ictx path_cond c /\
                     forall store env : locals, path_cond store env -> locals_wf Gstore store -> locals_wf Genv env ->
                                                holds_all store ictx -> interp_command store env c = interp_command store env c)
      by (split; [ exact H_c | reflexivity ]).
    unfold min_skip_delete. repeat (case_match; try exact H_id). clear H_id. subst.
    lazymatch goal with H : below_of _ _ = Some _ |- _ => apply below_of_spec in H as (-> & H_x & H_m) end.
    cbn [forallb] in *. split_conds.
    inversion H_c as [ | | | | ? ? t' ? H_t H_e H_post | | ]; subst.
    destruct (filter_ty_inv _ _ _ _ _ _ _ _ H_e) as (tr & -> & H_l & H_p).
    inversion H_p; subst. lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OLess _ _) TBool |- _ =>
      destruct (below_ty_inv _ _ _ _ _ _ H_x H) as (rt & -> & H_a & H_hi) end.
    split.
    1:{ constructor; [ eapply some_below_ty; eassumption | | constructor ].
        econstructor; [ exact H_t | exact H_e | ]. intros store env [ H_pc _ ]; intros. apply H_post; assumption. }
    intros store env H_pc H_str H_env H_h.
    pose proof (H_str _ _ H_t) as H_v.
    lazymatch type of H_t with map.get _ ?y = _ => destruct (map.get store y) as [ v | ] eqn:E_v; [ | contradiction ] end.
    destruct v as [ | | | | vs | | | | | ]; inversion H_v; subst.
    lazymatch type of H_l with type_of _ _ ?l _ => assert (E_l : interp_expr store env l = VList vs) by (cbn [interp_expr]; unfold get_local; rewrite E_v; reflexivity) end.
    destruct (interp_some_below _ _ _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a H_hi H_x H_m E_l) as (b & E_b & H_b).
    change (interp_command store env (CIf ?c ?c1 ?c2))
      with (match interp_expr store env c with
            | VBool b => if b then interp_command store env c1 else interp_command store env c2
            | _ => store
            end).
    rewrite E_b. destruct b; [ reflexivity | ].
    change (interp_command store env (CAssign ?y ?e)) with (map.put store y (interp_expr store env e)).
    rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun _ => true) vs E_l).
    2:{ intros v H_in. transitivity (interp_unop ONot (VBool false)); [ | reflexivity ].
        rewrite <- (H_b eq_refl v H_in). reflexivity. }
    replace (filter (fun _ => true) vs) with vs by (clear; induction vs; cbn; congruence).
    symmetry. apply Properties.map.put_idemp. exact E_v.
  Qed.
End WithMap.
