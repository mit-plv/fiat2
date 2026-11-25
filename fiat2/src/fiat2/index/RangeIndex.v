Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.TransfUtils fiat2.Invariant fiat2.index.IndexUtils fiat2.index.DictIndex fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* Range queries on an integer attribute, answered by a ranged dictionary
   index: the rows with the attribute in a range are the buckets of the keys in
   that range, and the index of the rows in, or out of, a range is the index
   restricted to the keys in, or out of, it. *)

(* lo <= x.a < hi, with either bound left out *)
Definition range_cond (x a : string) (lo hi : option expr) : expr :=
  match lo, hi with
  | Some l, Some h => EBinop OAnd (EUnop ONot (EBinop OLess (EAccess (EVar x) a) l)) (EBinop OLess (EAccess (EVar x) a) h)
  | Some l, None => EUnop ONot (EBinop OLess (EAccess (EVar x) a) l)
  | None, Some h => EBinop OLess (EAccess (EVar x) a) h
  | None, None => EAtom (ABool true)
  end.

Definition range_of (x : string) (p : expr) : option (string * option expr * option expr) :=
  match p with
  | EBinop OAnd (EUnop ONot (EBinop OLess (EAccess (EVar x1) a) l)) (EBinop OLess (EAccess (EVar x2) a') h) =>
      if String.eqb x x1 && String.eqb x x2 && String.eqb a a' && negb (free_immut_in x l) && negb (free_immut_in x h)
      then Some (a, Some l, Some h) else None
  | EUnop ONot (EBinop OLess (EAccess (EVar x1) a) l) =>
      if String.eqb x x1 && negb (free_immut_in x l) then Some (a, Some l, None) else None
  | EBinop OLess (EAccess (EVar x1) a) h =>
      if String.eqb x x1 && negb (free_immut_in x h) then Some (a, None, Some h) else None
  | _ => None
  end.

Definition bound (b : option expr) : expr :=
  match b with
  | Some e => EUnop OSome e
  | None => EAtom (ANone (Some TInt))
  end.

Definition range_read_of (e : expr) : option (string * expr * option expr * option expr) :=
  match e with
  | flatmap_filter_bag (EUnop OBagOfList l) x p x' _ _ =>
      if String.eqb x x' then option_map (fun '(a, lo, hi) => (a, l, lo, hi)) (range_of x p) else None
  | _ => None
  end.

Definition range_read_head (e : expr) : expr :=
  match range_read_of e with
  | Some (attr, l, lo, hi) =>
      EFlatmap LikeBag (EUnop ODictValues (ETernop ODictRange (dict_fold Ranged attr l) (bound lo) (bound hi)))
        "_b" (EVar "_b")
  | None => e
  end.

(* The rows of l kept, or dropped, by a range on the attribute of their index *)
Definition range_write_of (e : expr) : option (ternop * string * expr * option expr * option expr) :=
  match dict_fold_of e with
  | Some (Ranged, attr, flatmap_filter_list l x p x' _ _) =>
      if String.eqb x x' then
        match range_of x p, p with
        | Some (a, lo, hi), _ => if String.eqb a attr then Some (ODictRange, attr, l, lo, hi) else None
        | None, EUnop ONot q =>
            match range_of x q with
            | Some (a, lo, hi) => if String.eqb a attr then Some (ODictRangeDelete, attr, l, lo, hi) else None
            | None => None
            end
        | None, _ => None
        end
      else None
  | _ => None
  end.

Definition range_write_head (e : expr) : expr :=
  match range_write_of e with
  | Some (o, attr, l, lo, hi) => ETernop o (dict_fold Ranged attr l) (bound lo) (bound hi)
  | None => e
  end.

Definition bound_free (x : string) (b : option expr) : Prop :=
  match b with
  | Some e => free_immut_in x e = false
  | None => True
  end.

Definition some_bound (lo hi : option expr) : Prop := lo <> None \/ hi <> None.

Lemma range_of_spec : forall x p a lo hi,
    range_of x p = Some (a, lo, hi) ->
    p = range_cond x a lo hi /\ bound_free x lo /\ bound_free x hi /\ some_bound lo hi.
Proof.
  unfold range_of, some_bound; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  all: injection H as <- <- <-; split_conds; cbn [range_cond bound_free].
  all: repeat split; auto; solve [ left; discriminate | right; discriminate ].
Qed.

Lemma range_read_of_spec : forall e attr l lo hi,
    range_read_of e = Some (attr, l, lo, hi) ->
    exists x t1 t2, e = flatmap_filter_bag (EUnop OBagOfList l) x (range_cond x attr lo hi) x t1 t2 /\
                      bound_free x lo /\ bound_free x hi /\ some_bound lo hi.
Proof.
  unfold range_read_of, option_map; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  lazymatch goal with Hr : range_of _ _ = Some _ |- _ => apply range_of_spec in Hr as (-> & ? & ? & ?) end.
  injection H as <- <- <- <-. split_conds. eauto 7.
Qed.

Lemma range_write_of_spec : forall e o attr l lo hi,
    range_write_of e = Some (o, attr, l, lo, hi) ->
    exists x t1 t2,
      (o = ODictRange /\ dict_fold_of e = Some (Ranged, attr, flatmap_filter_list l x (range_cond x attr lo hi) x t1 t2)
       \/ o = ODictRangeDelete /\
            dict_fold_of e = Some (Ranged, attr, flatmap_filter_list l x (EUnop ONot (range_cond x attr lo hi)) x t1 t2))
      /\ bound_free x lo /\ bound_free x hi /\ some_bound lo hi.
Proof.
  unfold range_write_of; intros * H.
  destruct (dict_fold_of e) as [ [ [ [ | ] attr' ] u ] | ] eqn:E_f; try discriminate.
  repeat (destruct_match_hyp; try discriminate).
  all: injection H as <- <- <- <- <-; split_conds.
  all: lazymatch goal with H : range_of _ _ = Some _ |- _ => apply range_of_spec in H as (-> & ? & ? & ?) end.
  all: do 3 eexists; split; [ | eauto ]; auto.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Definition bound_ty (Gstore Genv : tenv) (b : option expr) : Prop :=
    match b with
    | Some e => type_of Gstore Genv e TInt
    | None => True
    end.

  Definition int_bound (store env : locals) (b : option expr) : Prop :=
    match b with
    | Some e => exists z, interp_expr store env e = VInt z
    | None => True
    end.

  Lemma range_cond_ty_inv : forall (Gstore Genv : tenv) x a lo hi tr,
      bound_free x lo -> bound_free x hi -> some_bound lo hi ->
      type_of Gstore (map.put Genv x tr) (range_cond x a lo hi) TBool ->
      exists rt, tr = TRecord rt /\ access_record rt a = Success TInt /\
                   bound_ty Gstore Genv lo /\ bound_ty Gstore Genv hi.
  Proof.
    unfold some_bound; intros * H_lo H_hi H_some H.
    destruct lo as [ l | ], hi as [ h | ]; cbn [range_cond bound_free bound_ty] in *;
      [ | | | destruct H_some as [ [] | [] ]; reflexivity ].
    all: inv_tys.
    all: eexists; split; [ reflexivity | ].
    all: repeat split; try eassumption; eapply not_free_immut_put_ty; eassumption.
  Qed.

  Lemma bound_ty_sound : forall (Gstore Genv : tenv) b,
      bound_ty Gstore Genv b -> type_of Gstore Genv (bound b) (TOption TInt).
  Proof.
    destruct b; cbn [bound bound_ty]; intros H.
    1: econstructor; [ constructor | exact H ].
    1: repeat constructor.
  Qed.

  Lemma bound_ty_int : forall (Gstore Genv : tenv) b (store env : locals),
      tenv_wf Gstore -> tenv_wf Genv -> locals_wf Gstore store -> locals_wf Genv env ->
      bound_ty Gstore Genv b -> int_bound store env b.
  Proof.
    destruct b; cbn [bound_ty int_bound]; intros * H_Gs H_Ge H_str H_env H; [ | exact I ].
    pose proof (type_sound _ _ _ _ H H_Gs H_Ge _ _ H_str H_env) as H_v.
    inversion H_v; eexists; reflexivity.
  Qed.

  Lemma interp_range_cond : forall x a lo hi (store env : locals) v z,
      bound_free x lo -> bound_free x hi -> int_bound store env lo -> int_bound store env hi ->
      row_key a v = VInt z ->
      interp_expr store (map.put env x v) (range_cond x a lo hi)
      = VBool (in_key_range (interp_expr store env (bound lo)) (interp_expr store env (bound hi)) (row_key a v)).
  Proof.
    intros * H_lo H_hi H_ilo H_ihi H_z.
    assert (H_key : interp_expr store (map.put env x v) (EAccess (EVar x) a) = VInt z)
      by (cbn [interp_expr]; unfold get_local; rewrite map.get_put_same; exact H_z).
    rewrite H_z.
    destruct lo as [ l | ], hi as [ h | ]; cbn [range_cond bound_free int_bound bound interp_expr] in *.
    all: try rewrite H_key; repeat rewrite <- not_free_immut_put_sem by assumption.
    all: repeat lazymatch goal with H : exists _, _ |- _ => destruct H as [ ? H ]; rewrite H end.
    all: unfold in_key_range, above_lo, below_hi, value_ltb, Z.ltb; cbn [interp_unop interp_binop interp_atom value_compare].
    all: cbn; unfold Z.ltb; repeat destruct (Z.compare _ _); reflexivity.
  Qed.

  Lemma dict_lookup_filter_key : forall (f : value -> bool) k (d : list (value * value)),
      dict_lookup k (filter (fun p => f (fst p)) d) = if f k then dict_lookup k d else None.
  Proof.
    induction d as [ | [ k' v ] d IH ]; cbn [filter dict_lookup fst]; [ destruct (f k); reflexivity | ].
    destruct (value_eqb k k') eqn:E.
    1:{ apply value_eqb_eq in E; subst k'. destruct (f k) eqn:E_f; cbn [dict_lookup];
        [ rewrite value_eqb_refl; reflexivity | exact IH ]. }
    1:{ destruct (f k'); cbn [dict_lookup]; rewrite ?E; exact IH. }
  Qed.

  Lemma dict_wf_filter : forall (g : value * value -> bool) d, dict_wf d -> dict_wf (filter g d).
  Proof.
    induction d as [ | [ k v ] d IH ]; cbn [filter dict_wf]; intros H; [ exact I | ].
    destruct H as [ H_hd H_wf ]. destruct (g (k, v)); [ cbn [dict_wf]; split | ]; auto.
    intros k' v' H_in. apply filter_In in H_in as [ H_in _ ]. eauto.
  Qed.

  Lemma filter_key_filter : forall attr (f : value -> bool) k vs,
      filter (fun v => value_eqb (row_key attr v) k) (filter (fun v => f (row_key attr v)) vs)
      = if f k then filter (fun v => value_eqb (row_key attr v) k) vs else nil.
  Proof.
    induction vs as [ | v vs IH ]; cbn [filter]; [ destruct (f k); reflexivity | ].
    destruct (value_eqb (row_key attr v) k) eqn:E.
    1:{ pose proof E as E'. apply value_eqb_eq in E'. rewrite E'.
        destruct (f k) eqn:E_f; cbn [filter]; rewrite ?E, IH, ?E_f; reflexivity. }
    1:{ destruct (f (row_key attr v)); cbn [filter]; rewrite ?E; exact IH. }
  Qed.

  Lemma fold_dict_step_filter : forall attr (f : value -> bool) vs d,
      fold_right (dict_step attr) (VDict nil) vs = VDict d ->
      fold_right (dict_step attr) (VDict nil) (filter (fun v => f (row_key attr v)) vs)
      = VDict (filter (fun p => f (fst p)) d).
  Proof.
    intros * E.
    destruct (fold_dict_step_wf attr (filter (fun v => f (row_key attr v)) vs)) as (d' & E' & H_wf').
    destruct (fold_dict_step_wf attr vs) as (d0 & E0 & H_wf0). rewrite E in E0. injection E0 as <-.
    rewrite E'. f_equal. apply dict_wf_lookup_ext; [ exact H_wf' | apply dict_wf_filter; exact H_wf0 | ].
    intros k. rewrite (fold_dict_step_lookup _ _ _ _ E'), dict_lookup_filter_key, filter_key_filter.
    destruct (f k); [ exact (eq_sym (fold_dict_step_lookup _ _ _ _ E)) | reflexivity ].
  Qed.

  Lemma dict_lookup_delete_Permutation : forall (a : value) d,
      Permutation d (match dict_lookup a d with
                     | Some v => (a, v) :: dict_delete a d
                     | None => dict_delete a d
                     end).
  Proof.
    induction d as [ | [ k v ] d IH ]; cbn [dict_lookup dict_delete]; auto.
    destruct (value_eqb a k) eqn:E.
    1: apply value_eqb_eq in E; subst; reflexivity.
    destruct (dict_lookup a d).
    1: eapply perm_trans; [ apply perm_skip, IH | apply perm_swap ].
    1: apply perm_skip, IH.
  Qed.

  Lemma dict_insert_Permutation : forall (a v : value) d,
      StronglySorted (fun p p' => is_true (dict_entry_leb p p')) d ->
      Permutation (dict_insert a v d) ((a, v) :: dict_delete a d).
  Proof.
    induction d as [ | [ k w ] d IH ]; intros H_s; cbn [dict_insert]; auto.
    destruct (value_ltb a k) eqn:E_lt.
    1: rewrite dict_delete_lt_head; auto.
    destruct (value_eqb a k) eqn:E_eq.
    1: apply value_eqb_eq in E_eq; subst; cbn [dict_delete]; rewrite value_eqb_refl; reflexivity.
    cbn [dict_delete]. rewrite E_eq. inversion H_s; subst.
    eapply perm_trans; [ apply perm_skip, IH; assumption | apply perm_swap ].
  Qed.

  Definition bag_rows (v : value) : list value :=
    match v with
    | VBag b => bag_to_list b
    | _ => nil
    end.

  Lemma bag_rows_insert : forall b v, Permutation (bag_rows (interp_binop OBagInsert (VBag b) v)) (v :: bag_rows (VBag b)).
  Proof.
    intros. cbn [interp_binop bag_rows].
    destruct (bag_to_list__bag_insert v b) as (b1 & b2 & <- & ->).
    rewrite <- bag_to_list_app. apply Permutation_sym, Permutation_middle.
  Qed.

  (* The buckets of an index hold its rows *)
  Lemma fold_dict_step_rows : forall attr vs d,
      fold_right (dict_step attr) (VDict nil) vs = VDict d ->
      Permutation (flat_map bag_rows (List.map snd d)) vs.
  Proof.
    induction vs as [ | v vs IH ]; cbn [fold_right]; intros d H.
    1: injection H as <-; constructor.
    destruct (fold_dict_step_sorted attr vs) as (d0 & E0 & H_s). rewrite E0 in H.
    cbn [dict_step] in H. injection H as <-. specialize (IH _ E0).
    set (k := row_key attr v).
    eapply perm_trans; [ apply Permutation_flat_map, Permutation_map, dict_insert_Permutation, H_s | ].
    cbn [List.map flat_map snd].
    pose proof (Permutation_flat_map bag_rows (Permutation_map snd (dict_lookup_delete_Permutation k d0))) as H_d0.
    pose proof (fold_dict_step_bucket attr vs k d0 E0) as H_b. unfold bucket in H_b |- *.
    destruct (dict_lookup k d0) as [ b | ]; subst.
    1:{ cbn [List.map flat_map snd] in H_d0.
        eapply perm_trans; [ apply Permutation_app_tail, bag_rows_insert | ]. cbn [app].
        apply perm_skip. eapply perm_trans; [ apply Permutation_sym, H_d0 | exact IH ]. }
    1:{ eapply perm_trans; [ apply Permutation_app_tail, bag_rows_insert | ]. cbn [app bag_rows bag_to_list].
        apply perm_skip. eapply perm_trans; [ apply Permutation_sym, H_d0 | exact IH ]. }
  Qed.

  Lemma interp_range_rows : forall attr (f : value -> bool) vs,
      exists d, dict_of attr (VList vs) = VDict d /\
                  Permutation (flat_map bag_rows (List.map snd (filter (fun p => f (fst p)) d)))
                    (filter (fun v => f (row_key attr v)) vs).
  Proof.
    intros. destruct (fold_dict_step_sorted attr vs) as (d & E & _).
    exists d; split; [ exact E | ]. apply (fold_dict_step_rows attr). apply fold_dict_step_filter; exact E.
  Qed.

  Lemma rows_int_key : forall (Gstore Genv : tenv) l rt attr (store env : locals) vs,
      tenv_wf Gstore -> tenv_wf Genv -> locals_wf Gstore store -> locals_wf Genv env ->
      type_of Gstore Genv l (TList (TRecord rt)) -> access_record rt attr = Success TInt ->
      interp_expr store env l = VList vs ->
      forall v, In v vs -> type_of_value v (TRecord rt) /\ exists z, row_key attr v = VInt z.
  Proof.
    intros * H_Gs H_Ge H_str H_env H_l H_a E v H_in.
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v. rewrite E in H_v.
    inversion H_v; subst. rewrite Forall_forall in *. split; [ auto | ].
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    lazymatch goal with H : type_wf (TRecord _) |- _ => rename H into H_rwf end.
    assert (H_t : type_of_value (interp_expr store (map.put env "_v" v) (EAccess (EVar "_v") attr)) TInt).
    1:{ assert (H_ty : type_of Gstore (map.put Genv "_v" (TRecord rt)) (EAccess (EVar "_v") attr) TInt)
          by (econstructor; [ constructor; apply map.get_put_same | exact H_a ]).
        eapply type_sound; [ exact H_ty | exact H_Gs | | exact H_str | ].
        1: apply tenv_wf_step; assumption.
        1: apply locals_wf_step; auto. }
    cbn [interp_expr] in H_t. unfold get_local in H_t. rewrite map.get_put_same in H_t.
    inversion H_t as [ z E_z | | | | | | | | | | ]. exists z. exact (eq_sym E_z).
  Qed.

  Theorem range_read_head_sound : expr_transf_sound (locals := locals) range_read_head.
  Proof.
    unfold expr_transf_sound, range_read_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (range_read_of e) as [ [ [ [ attr l ] lo ] hi ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply range_read_of_spec in E as (x & t1 & t2 & -> & H_lo & H_hi & H_some).
    apply filter_bag_ty_inv in H_e as (tr & -> & H_l & H_p).
    destruct (range_cond_ty_inv _ _ _ _ _ _ _ H_lo H_hi H_some H_p) as (rt & -> & H_a & H_tlo & H_thi).
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFlatmap_Bag with (t1 := TBag (TRecord rt)).
        1:{ econstructor; [ constructor | ].
            econstructor; [ constructor | apply dict_fold_ty; eassumption | apply bound_ty_sound; assumption
                          | apply bound_ty_sound; assumption ]. }
        1: constructor; apply map.get_put_same. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a E_l) as H_rows.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_tlo) as H_ilo.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_thi) as H_ihi.
        set (LO := interp_expr store env (bound lo)). set (HI := interp_expr store env (bound hi)).
        rewrite (interp_filter_bag_in _ _ _ _ _ _ _ (fun v => in_key_range LO HI (row_key attr v)) vs E_l).
        2:{ intros v H_in. destruct (H_rows v H_in) as [ _ [ z H_z ] ].
            apply interp_range_cond with (z := z); assumption. }
        cbn [interp_expr]. rewrite (interp_dict_fold_of _ _ _ _ _ _ (dict_fold_of_dict_fold Ranged attr l)), E_l.
        fold LO HI.
        destruct (interp_range_rows attr (in_key_range LO HI) vs) as (d & -> & H_perm).
        cbn [interp_ternop interp_unop]. f_equal. apply Permutation_list_to_bag_eq.
        unfold get_local. erewrite flat_map_ext by (intros; rewrite map.get_put_same; reflexivity).
        change (fun v => match v with VBag l2 => bag_to_list l2 | _ => nil end) with bag_rows.
        eapply perm_trans; [ apply Permutation_flat_map, list_to_bag_to_list_Permutation | exact H_perm ]. }
  Qed.

  Theorem range_write_head_sound : expr_transf_sound (locals := locals) range_write_head.
  Proof.
    unfold expr_transf_sound, range_write_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (range_write_of e) as [ [ [ [ [ o attr ] l ] lo ] hi ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply range_write_of_spec in E as (x & t1 & t2 & H_o & H_lo & H_hi & H_some).
    assert (H_f : exists p, dict_fold_of e = Some (Ranged, attr, flatmap_filter_list l x p x t1 t2) /\
                              (o = ODictRange /\ p = range_cond x attr lo hi \/
                                 o = ODictRangeDelete /\ p = EUnop ONot (range_cond x attr lo hi)))
      by (destruct H_o as [ [ -> H ] | [ -> H ] ]; eauto).
    clear H_o. destruct H_f as (p & E_f & H_op).
    destruct (dict_fold_of_ty _ _ _ _ _ _ _ E_f H_e) as (rt & kt & H_F & H_a & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p). injection E_tr as <-.
    assert (H_c : type_of Gstore (map.put Genv x (TRecord rt)) (range_cond x attr lo hi) TBool)
      by (destruct H_op as [ [ _ -> ] | [ _ -> ] ]; [ exact H_p | inv_tys; assumption ]).
    destruct (range_cond_ty_inv _ _ _ _ _ _ _ H_lo H_hi H_some H_c) as (rt' & E_rt & H_a' & H_tlo & H_thi).
    injection E_rt as <-. rewrite H_a in H_a'. injection H_a' as ->.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ destruct H_op as [ [ -> _ ] | [ -> _ ] ].
        all: econstructor; [ constructor | apply dict_fold_ty; eassumption | apply bound_ty_sound; assumption
                           | apply bound_ty_sound; assumption ]. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a E_l) as H_rows.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_tlo) as H_ilo.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_thi) as H_ihi.
        set (LO := interp_expr store env (bound lo)). set (HI := interp_expr store env (bound hi)).
        assert (H_in : forall v, In v vs ->
                         interp_expr store (map.put env x v) (range_cond x attr lo hi) = VBool (in_key_range LO HI (row_key attr v)))
          by (intros v H_in; destruct (H_rows v H_in) as [ _ [ z H_z ] ]; apply interp_range_cond with (z := z); assumption).
        rewrite (interp_dict_fold_of _ _ _ _ _ _ E_f).
        change (interp_expr store env (ETernop o ?a ?b ?c))
          with (interp_ternop o (interp_expr store env a) (interp_expr store env b) (interp_expr store env c)).
        rewrite (interp_dict_fold_of _ _ _ _ _ _ (dict_fold_of_dict_fold Ranged attr l)), E_l. fold LO HI.
        destruct (fold_dict_step_sorted attr vs) as (d & E_d & _).
        destruct H_op as [ [ -> -> ] | [ -> -> ] ].
        1:{ rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => in_key_range LO HI (row_key attr v)) vs E_l H_in).
            cbn [dict_of interp_ternop]. rewrite E_d. symmetry. apply fold_dict_step_filter with (f := in_key_range LO HI); exact E_d. }
        1:{ rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (in_key_range LO HI (row_key attr v))) vs E_l).
            2: intros v H_v'; cbn [interp_expr]; rewrite H_in by exact H_v'; reflexivity.
            cbn [dict_of interp_ternop]. rewrite E_d.
            symmetry. apply fold_dict_step_filter with (f := fun k => negb (in_key_range LO HI k)); exact E_d. } }
  Qed.

  Definition has_range_for (ictx : list invariant) (e : expr) : bool :=
    match range_read_of e with
    | Some (attr, l, _, _) => has_dict ictx attr l Ranged
    | None => false
    end.

  Definition range_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if has_range_for ictx e then range_read_head e else e.

  Theorem range_lookup_rule_sound : ictx_rule_sound (locals := locals) range_lookup_rule.
  Proof.
    apply (gated_rule_sound (fun ictx _ e => has_range_for ictx e)). exact range_read_head_sound.
  Qed.
End WithMap.
