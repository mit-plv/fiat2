Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.TransfUtils fiat2.Invariant fiat2.FlatmapForms fiat2.index.IndexInterface fiat2.index.IndexUtils
  fiat2.index.DictIndex fiat2.index.RangeIndex.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

Local Ltac get_var := repeat (rewrite map.get_put_diff by discriminate); apply map.get_put_same.

(* A nested index on a ranged attribute a and an attribute b, as Kafka's window store keeps its records: from
   each value of a, in order, to a dictionary from each value of b to the bag of the rows with both. It
   answers what the ranged index on a answers, and a range on a with b equal to a key by reading, in each
   inner dictionary in the range, only the key's bucket. *)

(* A row goes into the inner dictionary of its value of a, made empty if there is none *)
Definition nest_body (a b : string) : expr :=
  ETernop OInsert (EVar "_acc") (EAccess (EVar "_tup") a)
    (ELet (EOptMatch (EBinop OLookup (EVar "_acc") (EAccess (EVar "_tup") a)) (EAtom (AEmptyDict Unranged None)) "_d"
             (EVar "_d"))
       "_in" (dict_body b "_tup" "_in" "_b" None)).

Definition nest_fold (a b : string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Ranged None)) "_tup" "_acc" (nest_body a b).

Definition nest_ty (ka kb : type) (rt : list (string * type)) : type := TDict Ranged ka (dict_ty Unranged kb rt).

Definition nest_idx_ty (a b : string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => nest_ty (get_attr_type rt a) (get_attr_type rt b) rt
  | _ => TUnit
  end.

Definition nest_idx (a b : string) : IndexInterface.index :=
  IndexInterface.mk "_h" (nest_fold a b (EVar "_h")) (nest_idx_ty a b) (fun t => tbl_has_attr a t && tbl_has_attr b t).

Definition nest_fold_of (e : expr) : option (string * string * expr) :=
  match e with
  | EFold l _ _ _ (ETernop OInsert _ (EAccess _ a) (ELet _ _ (ETernop OInsert _ (EAccess _ b) _))) =>
      if expr_eqb e (nest_fold a b l) then Some (a, b, l) else None
  | _ => None
  end.

Definition nest_aux_of (a : string) (l : expr) (i : invariant) : option (string * expr) :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match nest_fold_of ti with
      | Some (a', b, EVar h') =>
          if String.eqb a a' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (b, access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The inner attribute and the stored nested index of the rows l on a, if the context has one *)
Fixpoint nest_aux (ictx : list invariant) (a : string) (l : expr) : option (string * expr) :=
  match ictx with
  | nil => None
  | i :: ictx => match nest_aux_of a l i with
                 | Some r => Some r
                 | None => nest_aux ictx a l
                 end
  end.

Definition nest_read_head (ictx : list invariant) (e : expr) : expr :=
  match nest_fold_of e with
  | Some (a, b, l) => match nest_aux ictx a l with
                      | Some (b', aux) => if String.eqb b b' then aux else e
                      | None => e
                      end
  | None => e
  end.

Lemma nest_fold_of_spec : forall e a b l, nest_fold_of e = Some (a, b, l) -> e = nest_fold a b l.
Proof.
  unfold nest_fold_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <-. apply expr_eqb_true. assumption.
Qed.

Lemma nest_fold_of_nest_fold : forall a b l, nest_fold_of (nest_fold a b l) = Some (a, b, l).
Proof.
  intros. unfold nest_fold_of, nest_fold, nest_body, dict_body, key_body. rewrite expr_eqb_refl. reflexivity.
Qed.

Lemma nest_aux_spec : forall ictx a l b aux,
    nest_aux ictx a l = Some (b, aux) ->
    exists tbl id_path aux_path h,
      In (IndexInv tbl id_path aux_path h (nest_fold a b (EVar h))) ictx /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [nest_aux]; intros * H; [ discriminate | ].
  destruct (nest_aux_of a l i) as [ [ b' aux' ] | ] eqn:E.
  1:{ injection H as <- <-. unfold nest_aux_of in E. destruct i; try discriminate.
      destruct (nest_fold_of to_idx) as [ [ [ a' b'' ] [ ] ] | ] eqn:E_f; try discriminate.
      destruct (_ && _) eqn:E_c; [ | discriminate ]. injection E as <- <-.
      repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
      repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
      lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst end.
      apply nest_fold_of_spec in E_f as ->. do 4 eexists; split; [ left; reflexivity | auto ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & H_in & H_rest).
      do 4 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

(* The rows of l kept, or dropped, by a range on the outer attribute of their nested index *)
Definition nest_write_of (e : expr) : option (ternop * string * string * expr * option expr * option expr) :=
  match nest_fold_of e with
  | Some (a, b, flatmap_filter_list l x p x' _ _) =>
      if String.eqb x x' then
        match range_of x p, p with
        | Some (a', lo, hi), _ => if String.eqb a a' then Some (ODictRange, a, b, l, lo, hi) else None
        | None, EUnop ONot q =>
            match range_of x q with
            | Some (a', lo, hi) => if String.eqb a a' then Some (ODictRangeDelete, a, b, l, lo, hi) else None
            | None => None
            end
        | None, _ => None
        end
      else None
  | _ => None
  end.

Definition nest_write_head (e : expr) : expr :=
  match nest_write_of e with
  | Some (o, a, b, l, lo, hi) => ETernop o (nest_fold a b l) (bound lo) (bound hi)
  | None => e
  end.

Lemma nest_write_of_spec : forall e o a b l lo hi,
    nest_write_of e = Some (o, a, b, l, lo, hi) ->
    exists x t1 t2 p,
      e = nest_fold a b (flatmap_filter_list l x p x t1 t2) /\
      (o = ODictRange /\ p = range_cond x a lo hi \/ o = ODictRangeDelete /\ p = EUnop ONot (range_cond x a lo hi)) /\
      bound_free x lo /\ bound_free x hi /\ some_bound lo hi.
Proof.
  unfold nest_write_of; intros * H.
  destruct (nest_fold_of e) as [ [ [ a' b' ] u ] | ] eqn:E_f; try discriminate.
  apply nest_fold_of_spec in E_f as ->.
  repeat (destruct_match_hyp; try discriminate).
  all: injection H as <- <- <- <- <- <-; split_conds.
  all: lazymatch goal with H : range_of _ _ = Some _ |- _ => apply range_of_spec in H as (-> & ? & ? & ?) end.
  all: do 4 eexists; split; [ reflexivity | ]; split; [ | auto ]; auto.
Qed.

(* The rows with the outer attribute in a range are the buckets of the inner dictionaries in it *)
Definition nest_range (a b : string) (l : expr) (lo hi : option expr) : expr :=
  EFlatmap LikeBag (EUnop ODictValues (ETernop ODictRange (nest_fold a b l) (bound lo) (bound hi))) "_d"
    (EFlatmap LikeBag (EUnop ODictValues (EVar "_d")) "_b" (EVar "_b")).

Definition nest_range_head (ictx : list invariant) (e : expr) : expr :=
  match range_read_of e with
  | Some (a, l, lo, hi) => match nest_aux ictx a l with
                           | Some (b, _) => nest_range a b l lo hi
                           | None => e
                           end
  | None => e
  end.

(* The rows with the outer attribute in a range and the inner one equal to k, which reads neither the row nor
   the inner dictionary, are the buckets of k in the inner dictionaries in the range *)
Definition nest_lookup_of (e : expr) : option (string * string * expr * option expr * option expr * expr) :=
  match e with
  | flatmap_filter_bag (EUnop OBagOfList l) x (EBinop OAnd p (EBinop OEq (EAccess (EVar x1) b) k)) x' _ _ =>
      if String.eqb x x' && String.eqb x x1 && negb (free_immut_in x k) && negb (free_immut_in "_d" k) then
        option_map (fun '(a, lo, hi) => (a, b, l, lo, hi, k)) (range_of x p)
      else None
  | _ => None
  end.

Definition nest_lookup (a b : string) (l : expr) (lo hi : option expr) (k : expr) : expr :=
  EFlatmap LikeBag (EUnop ODictValues (ETernop ODictRange (nest_fold a b l) (bound lo) (bound hi))) "_d"
    (EOptMatch (EBinop OLookup (EVar "_d") k) (EAtom (AEmptyBag None)) "_b" (EVar "_b")).

Definition nest_lookup_head (ictx : list invariant) (e : expr) : expr :=
  match nest_lookup_of e with
  | Some (a, b, l, lo, hi, k) => match nest_aux ictx a l with
                                 | Some (b', _) => if String.eqb b b' then nest_lookup a b l lo hi k else e
                                 | None => e
                                 end
  | None => e
  end.

Lemma nest_lookup_of_spec : forall e a b l lo hi k,
    nest_lookup_of e = Some (a, b, l, lo, hi, k) ->
    exists x t1 t2,
      e = flatmap_filter_bag (EUnop OBagOfList l) x
            (EBinop OAnd (range_cond x a lo hi) (EBinop OEq (EAccess (EVar x) b) k)) x t1 t2 /\
      bound_free x lo /\ bound_free x hi /\ some_bound lo hi /\
      free_immut_in x k = false /\ free_immut_in "_d" k = false.
Proof.
  unfold nest_lookup_of, option_map; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <- <-. split_conds.
  lazymatch goal with H : range_of _ _ = Some _ |- _ => apply range_of_spec in H as (-> & ? & ? & ?) end.
  try rewrite Bool.negb_true_iff in *. do 3 eexists; split; [ reflexivity | auto ].
Qed.

(* The semantics: the ranged index on a, with each bucket replaced by the index on b of its rows *)
Definition inner_of (kb : value -> value) (B : value) : value := dict_of kb (VList (bag_rows B)).

Definition map_vals (f : value -> value) (d : list (value * value)) : list (value * value) :=
  List.map (fun p => (fst p, f (snd p))) d.

Definition nest_of (ka kb : value -> value) (v : value) : value :=
  match dict_of ka v with
  | VDict d => VDict (map_vals (inner_of kb) d)
  | _ => VUnit
  end.

Definition nest_step (ka kb : value -> value) (v acc : value) : value :=
  match acc with
  | VDict d =>
      VDict (dict_insert (ka v) (dict_step kb v (match dict_lookup (ka v) d with Some x => x | None => VDict nil end)) d)
  | _ => VUnit
  end.

Lemma map_vals_insert : forall f k x d, map_vals f (dict_insert k x d) = dict_insert k (f x) (map_vals f d).
Proof.
  induction d as [ | [ k' x' ] d IH ]; cbn [dict_insert map_vals List.map fst snd]; [ reflexivity | ].
  destruct (value_ltb k k'); [ reflexivity | ]. destruct (value_eqb k k'); [ reflexivity | ].
  cbn [List.map fst snd]. f_equal. exact IH.
Qed.

Lemma map_vals_lookup : forall f k d, dict_lookup k (map_vals f d) = option_map f (dict_lookup k d).
Proof.
  induction d as [ | [ k' x' ] d IH ]; cbn [dict_lookup map_vals List.map fst snd]; [ reflexivity | ].
  destruct (value_eqb k k'); [ reflexivity | exact IH ].
Qed.

Lemma map_vals_filter : forall f (g : value -> bool) d,
    map_vals f (filter (fun p => g (fst p)) d) = filter (fun p => g (fst p)) (map_vals f d).
Proof.
  induction d as [ | [ k x ] d IH ]; cbn [filter map_vals List.map fst snd]; [ reflexivity | ].
  destruct (g k); cbn [List.map fst snd]; [ f_equal | ]; exact IH.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma dict_of_Permutation : forall (kf : value -> value) l l',
      Permutation l l' -> dict_of kf (VList l) = dict_of kf (VList l').
  Proof.
    intros * H. cbn [dict_of].
    destruct (fold_dict_step_wf kf l) as (d & E & H_wf). destruct (fold_dict_step_wf kf l') as (d' & E' & H_wf').
    rewrite E, E'. f_equal. apply dict_wf_lookup_ext; [ exact H_wf | exact H_wf' | ].
    intros k. rewrite (fold_dict_step_lookup _ _ _ _ E), (fold_dict_step_lookup _ _ _ _ E').
    apply opt_bag_Permutation, Permutation_filter; [ intros; reflexivity | exact H ].
  Qed.

  Lemma inner_of_insert : forall kb bl v,
      dict_step kb v (inner_of kb (VBag bl)) = inner_of kb (interp_binop OBagInsert (VBag bl) v).
  Proof.
    intros. unfold inner_of. rewrite (dict_of_Permutation _ _ _ (bag_rows_insert bl v)). reflexivity.
  Qed.

  Lemma fold_nest_step : forall ka kb vs, fold_right (nest_step ka kb) (VDict nil) vs = nest_of ka kb (VList vs).
  Proof.
    induction vs as [ | v vs IH ]; [ reflexivity | ].
    cbn [fold_right]. rewrite IH. unfold nest_of. cbn [dict_of fold_right].
    destruct (fold_dict_step_sorted ka vs) as (d0 & E0 & _). rewrite E0.
    cbn [nest_step dict_step]. rewrite map_vals_insert, map_vals_lookup.
    pose proof (fold_dict_step_bucket ka vs (ka v) d0 E0) as H_b.
    unfold bucket in H_b |- *. f_equal. f_equal.
    destruct (dict_lookup (ka v) d0) as [ B | ]; cbn [option_map]; subst.
    1: apply inner_of_insert.
    1: change (VDict nil) with (inner_of kb (VBag nil)); apply inner_of_insert.
  Qed.

  Lemma interp_nest_body : forall a b (store env : locals) v acc,
      map.get env "_tup" = Some v -> map.get env "_acc" = Some acc ->
      interp_expr store env (nest_body a b) = nest_step (row_key a) (row_key b) v acc.
  Proof.
    intros * H_tup H_acc. unfold nest_body. cbn [interp_expr]. unfold get_local. rewrite H_tup, H_acc.
    destruct acc; try reflexivity. cbn [interp_binop interp_ternop nest_step].
    f_equal. f_equal. erewrite interp_dict_body with (v := v);
      [ | rewrite map.get_put_diff by discriminate; exact H_tup | apply map.get_put_same ].
    unfold row_key. lazymatch goal with |- context [ dict_lookup ?k l ] => destruct (dict_lookup k l) end.
    all: cbn [interp_atom]; try rewrite map.get_put_same; reflexivity.
  Qed.

  Lemma interp_nest_fold : forall a b l (store env : locals),
      interp_expr store env (nest_fold a b l) =
        match interp_expr store env l with
        | VList vs => nest_of (row_key a) (row_key b) (VList vs)
        | _ => VUnit
        end.
  Proof.
    intros. unfold nest_fold. rewrite interp_EFold. destruct (interp_expr store env l); try reflexivity.
    change (interp_expr store env (EAtom (AEmptyDict Ranged None))) with (VDict nil).
    rewrite <- fold_nest_step. apply fold_right_ext; intros v acc. apply interp_nest_body; get_var.
  Qed.

  Lemma nest_fold_ty : forall (Gstore Genv : tenv) a b l rt ka kb,
      type_wf (TRecord rt) -> access_record rt a = Success ka -> access_record rt b = Success kb ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore Genv (nest_fold a b l) (nest_ty ka kb rt).
  Proof.
    unfold nest_fold, nest_body, nest_ty, dict_ty; intros * H_wf H_a H_b H_l.
    pose proof (access_record_ty_wf _ _ _ H_wf H_a) as H_ka.
    pose proof (access_record_ty_wf _ _ _ H_wf H_b) as H_kb.
    assert (H_in : type_wf (TDict Unranged kb (TBag (TRecord rt)))) by (constructor; [ exact H_kb | constructor; exact H_wf ]).
    econstructor; [ exact H_l | constructor; constructor; [ exact H_ka | exact H_in ] | ].
    econstructor; [ constructor | constructor; get_var | econstructor; [ constructor; get_var | exact H_a ] | ].
    econstructor.
    1:{ econstructor.
        1: econstructor; [ constructor | constructor; get_var | econstructor; [ constructor; get_var | exact H_a ] ].
        1: constructor; constructor; [ exact H_kb | apply WFTBag; exact H_wf ].
        1: constructor; apply map.get_put_same. }
    1: apply dict_body_ty; [ exact H_wf | exact H_b | get_var | apply map.get_put_same ].
  Qed.

  Lemma nest_fold_ty_inv : forall (Gstore Genv : tenv) a b l t,
      type_of Gstore Genv (nest_fold a b l) t ->
      exists rt ka kb, type_of Gstore Genv l (TList (TRecord rt)) /\ access_record rt a = Success ka /\
                         access_record rt b = Success kb /\ t = nest_ty ka kb rt.
  Proof.
    intros * H. unfold nest_fold, nest_body, dict_body, key_body in H. inversion H; subst.
    inv_tys.
    lazymatch goal with H : type_of _ _ (ELet _ _ _) _ |- _ => inversion H; subst; clear H end.
    inv_tys.
    repeat lazymatch goal with H : Some _ = Some _ |- _ => injection H as H; subst end.
    do 3 eexists; split; [ eassumption | ]. repeat split; try eassumption.
  Qed.

  #[global] Instance nest_idx_ok (a b : string) : ok (nest_idx a b).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty nest_idx].
    intros t H_wf H_is. apply Bool.andb_true_iff in H_is as [ H_ia H_ib ]. unfold tbl_has_attr in H_ia, H_ib.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    rewrite inb_true_iff in H_ia, H_ib.
    apply In_access_record in H_ia as [ ka H_a ]. apply In_access_record in H_ib as [ kb H_b ].
    inversion H_wf; subst. cbn [nest_idx_ty].
    replace (get_attr_type rt a) with ka by (unfold get_attr_type; rewrite H_a; reflexivity).
    replace (get_attr_type rt b) with kb by (unfold get_attr_type; rewrite H_b; reflexivity).
    apply nest_fold_ty; auto. constructor. apply map.get_put_same.
  Qed.

  Lemma nest_aux_correct : forall (Gstore Genv : tenv) ictx a b l aux rt,
      Forall (inv_wf Gstore) ictx -> nest_aux ictx a l = Some (b, aux) ->
      type_of Gstore Genv l (TList (TRecord rt)) ->
      exists ka kb, access_record rt a = Success ka /\ access_record rt b = Success kb /\
                         type_of Gstore Genv aux (nest_ty ka kb rt) /\
                         forall (store env : locals), holds_all store ictx ->
                                                   interp_expr store env aux = interp_expr store env (nest_fold a b l).
  Proof.
    intros * H_ictx H_aux H_l.
    apply nest_aux_spec in H_aux as (tbl & id_path & aux_path & h & H_in & -> & ->).
    rewrite Forall_forall in H_ictx.
    destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
    destruct (nest_fold_ty_inv _ _ _ _ _ _ H_t) as (rt' & ka & kb & H_h & H_a & H_b & ->).
    inversion H_h; subst. rewrite map.get_put_same in *.
    lazymatch goal with H : Some _ = Some _ |- _ => injection H as <- end.
    exists ka, kb. repeat split; try assumption.
    intros store env H_hold. unfold holds_all in H_hold. rewrite Forall_forall in H_hold.
    rewrite (index_inv_sem _ _ _ _ _ _ _ (H_hold _ H_in)), !interp_nest_fold.
    cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity.
  Qed.

  Definition nest_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := nest_read_head ictx.

  Lemma nest_read_head_correct : forall (Gstore Genv : tenv) ictx e t,
      Forall (inv_wf Gstore) ictx -> type_of Gstore Genv e t ->
      type_of Gstore Genv (nest_read_head ictx e) t /\
                         forall (store env : locals), holds_all store ictx ->
                                     interp_expr store env (nest_read_head ictx e) = interp_expr store env e.
  Proof.
    unfold nest_read_head; intros * H_ictx H_e.
    destruct (nest_fold_of e) as [ [ [ a b ] l ] | ] eqn:E_f; [ | split; [ exact H_e | reflexivity ] ].
    destruct (nest_aux ictx a l) as [ [ b' aux ] | ] eqn:E_aux; [ | split; [ exact H_e | reflexivity ] ].
    destruct (String.eqb b b') eqn:E_b; [ | split; [ exact H_e | reflexivity ] ].
    apply String.eqb_eq in E_b; subst b'. apply nest_fold_of_spec in E_f as ->.
    destruct (nest_fold_ty_inv _ _ _ _ _ _ H_e) as (rt & ka & kb & H_l & H_a & H_b & ->).
    destruct (nest_aux_correct _ _ _ _ _ _ _ _ H_ictx E_aux H_l) as (ka' & kb' & H_a' & H_b' & H_aux & H_sem).
    rewrite H_a in H_a'. rewrite H_b in H_b'. injection H_a' as <-. injection H_b' as <-.
    split; [ exact H_aux | exact H_sem ].
  Qed.

  Theorem nest_read_rule_sound : expr_rule_ictx_sound (locals := locals) nest_read_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, nest_read_rule.
    intros ictx Gstore H_Gs H_ictx. split.
    1: intros e t Genv _ H_Ge H_e; apply (nest_read_head_correct _ Genv); assumption.
    1: intros store H_h e t Genv env _ H_Ge H_e H_str H_env; apply (nest_read_head_correct Gstore Genv _ _ t); assumption.
  Qed.
  Lemma nest_of_filter : forall a kb (f : value -> bool) vs,
      nest_of (row_key a) kb (VList (filter (fun v => f (row_key a v)) vs)) =
        match nest_of (row_key a) kb (VList vs) with
        | VDict d => VDict (filter (fun p => f (fst p)) d)
        | _ => VUnit
        end.
  Proof.
    intros. unfold nest_of. cbn [dict_of].
    destruct (fold_dict_step_sorted (row_key a) vs) as (d0 & E0 & _). rewrite E0.
    rewrite (fold_dict_step_filter _ _ _ _ E0). rewrite map_vals_filter. reflexivity.
  Qed.

  Theorem nest_write_head_sound : expr_rule_sound (locals := locals) nest_write_head.
  Proof.
    unfold expr_rule_sound, nest_write_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (nest_write_of e) as [ [ [ [ [ [ o a ] b ] l ] lo ] hi ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply nest_write_of_spec in E as (x & t1 & t2 & p & -> & H_op & H_lo & H_hi & H_some).
    destruct (nest_fold_ty_inv _ _ _ _ _ _ H_e) as (rt & ka & kb & H_F & H_a & H_b & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p). injection E_tr as <-.
    assert (H_c : type_of Gstore (map.put Genv x (TRecord rt)) (range_cond x a lo hi) TBool)
      by (destruct H_op as [ [ _ -> ] | [ _ -> ] ]; [ exact H_p | inv_tys; assumption ]).
    destruct (range_cond_ty_inv _ _ _ _ _ _ _ H_lo H_hi H_some H_c) as (rt' & E_rt & H_a' & H_tlo & H_thi).
    injection E_rt as <-. rewrite H_a in H_a'. injection H_a' as ->.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ destruct H_op as [ [ -> _ ] | [ -> _ ] ].
        all: econstructor; [ constructor | apply nest_fold_ty; eassumption | apply bound_ty_sound; assumption
                           | apply bound_ty_sound; assumption ]. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a E_l) as H_rows.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_tlo) as H_ilo.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_thi) as H_ihi.
        set (LO := interp_expr store env (bound lo)). set (HI := interp_expr store env (bound hi)).
        assert (H_in : forall v, In v vs ->
                         interp_expr store (map.put env x v) (range_cond x a lo hi) = VBool (in_key_range LO HI (row_key a v)))
          by (intros v H_in; destruct (H_rows v H_in) as [ _ [ z H_z ] ]; apply interp_range_cond with (z := z); assumption).
        change (interp_expr store env (ETernop o ?u ?w ?y))
          with (interp_ternop o (interp_expr store env u) (interp_expr store env w) (interp_expr store env y)).
        rewrite !interp_nest_fold, E_l. fold LO HI.
        destruct H_op as [ [ -> -> ] | [ -> -> ] ].
        1:{ rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => in_key_range LO HI (row_key a v)) vs E_l H_in).
            rewrite nest_of_filter. unfold nest_of. cbn [dict_of].
            destruct (fold_dict_step_sorted (row_key a) vs) as (d0 & E0 & _). rewrite E0. reflexivity. }
        1:{ rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (in_key_range LO HI (row_key a v))) vs E_l).
            2: intros v H_v'; cbn [interp_expr]; rewrite H_in by exact H_v'; reflexivity.
            rewrite (nest_of_filter a _ (fun k => negb (in_key_range LO HI k))). unfold nest_of. cbn [dict_of].
            destruct (fold_dict_step_sorted (row_key a) vs) as (d0 & E0 & _). rewrite E0. reflexivity. } }
  Qed.
  Lemma flat_map_Permutation_ext : forall A B (f g : A -> list B) l,
      (forall x, In x l -> Permutation (f x) (g x)) -> Permutation (flat_map f l) (flat_map g l).
  Proof.
    induction l as [ | x l IH ]; intros H; cbn [flat_map]; [ constructor | ].
    apply Permutation_app; [ apply H; left; reflexivity | apply IH; intros; apply H; right; assumption ].
  Qed.

  Lemma flat_map_filter : forall A B (g : B -> bool) (f : A -> list B) l,
      flat_map (fun x => filter g (f x)) l = filter g (flat_map f l).
  Proof.
    induction l as [ | x l IH ]; cbn [flat_map]; [ reflexivity | ]. rewrite filter_app, IH. reflexivity.
  Qed.

  Lemma filter_filter_and : forall A (g h : A -> bool) l, filter g (filter h l) = filter (fun v => h v && g v) l.
  Proof.
    induction l as [ | v l IH ]; cbn [filter]; [ reflexivity | ].
    destruct (h v); cbn [filter andb]; [ destruct (g v); cbn [filter]; rewrite IH | exact IH ]; reflexivity.
  Qed.

  Lemma flat_map_map_comp : forall A B C (f : B -> list C) (g : A -> B) l,
      flat_map f (List.map g l) = flat_map (fun x => f (g x)) l.
  Proof. induction l as [ | x l IH ]; cbn [flat_map List.map]; [ reflexivity | rewrite IH; reflexivity ]. Qed.

  Lemma map_snd_map_vals : forall f d, List.map snd (map_vals f d) = List.map f (List.map snd d).
  Proof. intros. unfold map_vals. rewrite !map_map. reflexivity. Qed.

  (* The rows of the inner dictionaries of the range, given how each inner dictionary's values are read *)
  Lemma nest_range_rows : forall a kb (f : value -> bool) (rows : value -> list value) vs d0,
      fold_right (dict_step (row_key a)) (VDict nil) vs = VDict d0 ->
      (forall B, Permutation (rows (inner_of kb B)) (bag_rows B)) ->
      Permutation (flat_map rows (List.map snd (filter (fun p => f (fst p)) (map_vals (inner_of kb) d0))))
        (filter (fun v => f (row_key a v)) vs).
  Proof.
    intros * E0 H_rows. rewrite <- map_vals_filter, map_snd_map_vals, flat_map_map_comp.
    eapply perm_trans; [ apply flat_map_Permutation_ext; intros B _; apply H_rows | ].
    apply (fold_dict_step_rows a). apply fold_dict_step_filter; exact E0.
  Qed.

  (* An inner dictionary's buckets hold the rows it was built from *)
  Lemma inner_rows : forall b B,
      Permutation
        (match inner_of (row_key b) B with
         | VDict D => flat_map bag_rows (bag_to_list (list_to_bag (List.map snd D)))
         | _ => nil
         end)
        (bag_rows B).
  Proof.
    intros. unfold inner_of. cbn [dict_of].
    destruct (fold_dict_step_sorted (row_key b) (bag_rows B)) as (D & E & _). rewrite E.
    eapply perm_trans; [ apply Permutation_flat_map, list_to_bag_to_list_Permutation | ].
    apply (fold_dict_step_rows b). exact E.
  Qed.

  (* An inner dictionary's bucket of a key holds the rows it was built from with that key *)
  Lemma inner_bucket : forall b B K,
      (match inner_of (row_key b) B with
       | VDict D => bucket K D
       | _ => VUnit
       end) = VBag (list_to_bag (filter (fun v => value_eqb (row_key b v) K) (bag_rows B))).
  Proof.
    intros. unfold inner_of. cbn [dict_of].
    destruct (fold_dict_step_sorted (row_key b) (bag_rows B)) as (D & E & _). rewrite E.
    apply fold_dict_step_bucket. exact E.
  Qed.
  Lemma interp_EFlatmap_Bag : forall (store env : locals) e1 x e2,
      interp_expr store env (EFlatmap LikeBag e1 x e2) =
        match interp_expr store env e1 with
        | VBag l1 => VBag (list_to_bag (flat_map (fun v => match interp_expr store (map.put env x v) e2 with
                                                           | VBag l2 => bag_to_list l2
                                                           | _ => nil
                                                           end) (bag_to_list l1)))
        | _ => VUnit
        end.
  Proof. reflexivity. Qed.

  Lemma nest_range_correct : forall (Gstore Genv : tenv) a b l lo hi x t1 t2 t,
      tenv_wf Gstore -> tenv_wf Genv ->
      bound_free x lo -> bound_free x hi -> some_bound lo hi ->
      type_of Gstore Genv (flatmap_filter_bag (EUnop OBagOfList l) x (range_cond x a lo hi) x t1 t2) t ->
      (forall rt, type_of Gstore Genv l (TList (TRecord rt)) -> exists kb, access_record rt b = Success kb) ->
      type_of Gstore Genv (nest_range a b l lo hi) t /\
        forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
          interp_expr store env (nest_range a b l lo hi) =
            interp_expr store env (flatmap_filter_bag (EUnop OBagOfList l) x (range_cond x a lo hi) x t1 t2).
  Proof.
    intros * H_Gs H_Ge H_lo H_hi H_some H_e H_kb.
    apply filter_bag_ty_inv in H_e as (tr & -> & H_l & H_p).
    destruct (range_cond_ty_inv _ _ _ _ _ _ _ H_lo H_hi H_some H_p) as (rt & -> & H_a & H_tlo & H_thi).
    destruct (H_kb rt H_l) as [ kb H_b ].
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFlatmap_Bag with (t1 := TDict Unranged kb (TBag (TRecord rt))).
        1:{ econstructor; [ constructor | ].
            econstructor; [ constructor | apply nest_fold_ty; eassumption | apply bound_ty_sound; assumption
                          | apply bound_ty_sound; assumption ]. }
        1:{ apply TyEFlatmap_Bag with (t1 := TBag (TRecord rt)).
            1: econstructor; [ constructor | constructor; apply map.get_put_same ].
            1: constructor; apply map.get_put_same. } }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a E_l) as H_rows.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_tlo) as H_ilo.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_thi) as H_ihi.
        set (LO := interp_expr store env (bound lo)). set (HI := interp_expr store env (bound hi)).
        rewrite (interp_filter_bag_in _ _ _ _ _ _ _ (fun v => in_key_range LO HI (row_key a v)) vs E_l).
        2:{ intros v H_in. destruct (H_rows v H_in) as [ _ [ z H_z ] ]. apply interp_range_cond with (z := z); assumption. }
        unfold nest_range. rewrite interp_EFlatmap_Bag.
        change (interp_expr store env (EUnop ODictValues ?u)) with (interp_unop ODictValues (interp_expr store env u)).
        change (interp_expr store env (ETernop ODictRange ?u ?w ?y))
          with (interp_ternop ODictRange (interp_expr store env u) (interp_expr store env w) (interp_expr store env y)).
        rewrite interp_nest_fold, E_l. fold LO HI.
        unfold nest_of. cbn [dict_of]. destruct (fold_dict_step_sorted (row_key a) vs) as (d0 & E0 & _). rewrite E0.
        cbn [interp_ternop interp_unop]. f_equal. apply Permutation_list_to_bag_eq.
        eapply perm_trans; [ apply Permutation_flat_map, list_to_bag_to_list_Permutation | ].
        unfold dict_range. apply nest_range_rows with (f := in_key_range LO HI); [ exact E0 | ].
        intros B. rewrite interp_EFlatmap_Bag.
        pose proof (inner_rows b B) as H_B. unfold inner_of in *. cbn [dict_of] in *.
        destruct (fold_dict_step_sorted (row_key b) (bag_rows B)) as (D & E & _). rewrite E in *.
        cbn [interp_expr interp_unop]. unfold get_local. rewrite map.get_put_same. cbn [interp_unop].
        eapply perm_trans; [ apply list_to_bag_to_list_Permutation | ].
        erewrite flat_map_ext; [ exact H_B | ]. intros v. rewrite map.get_put_same. reflexivity. }
  Qed.
  Lemma nest_lookup_correct : forall (Gstore Genv : tenv) a b l lo hi k x t1 t2 t,
      tenv_wf Gstore -> tenv_wf Genv ->
      bound_free x lo -> bound_free x hi -> some_bound lo hi ->
      free_immut_in x k = false -> free_immut_in "_d" k = false ->
      type_of Gstore Genv
        (flatmap_filter_bag (EUnop OBagOfList l) x
           (EBinop OAnd (range_cond x a lo hi) (EBinop OEq (EAccess (EVar x) b) k)) x t1 t2) t ->
      type_of Gstore Genv (nest_lookup a b l lo hi k) t /\
        forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
          interp_expr store env (nest_lookup a b l lo hi k) =
            interp_expr store env
              (flatmap_filter_bag (EUnop OBagOfList l) x
                 (EBinop OAnd (range_cond x a lo hi) (EBinop OEq (EAccess (EVar x) b) k)) x t1 t2).
  Proof.
    intros * H_Gs H_Ge H_lo H_hi H_some H_kx H_kd H_e.
    apply filter_bag_ty_inv in H_e as (tr & -> & H_l & H_p).
    inversion H_p; subst.
    lazymatch goal with H : type_of_binop OAnd _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (range_cond _ _ _ _) _ |- _ => rename H into H_c end.
    lazymatch goal with H : type_of _ _ (EBinop OEq _ _) _ |- _ => rename H into H_q end.
    destruct (range_cond_ty_inv _ _ _ _ _ _ _ H_lo H_hi H_some H_c) as (rt & -> & H_a & H_tlo & H_thi).
    inversion H_q; subst.
    lazymatch goal with H : type_of_binop OEq _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EAccess _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar x) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ x _) x = _ |- _ => rewrite map.get_put_same in H; injection H as <- end.
    lazymatch goal with H : access_record rt b = Success ?kb |- _ => rename H into H_b end.
    lazymatch goal with H : type_of _ (map.put _ x _) k _ |- _ => apply not_free_immut_put_ty in H; [ rename H into H_k | exact H_kx ] end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ eapply TyEFlatmap_Bag.
        1:{ econstructor; [ constructor | ].
            econstructor; [ constructor | apply nest_fold_ty; eassumption | apply bound_ty_sound; assumption
                          | apply bound_ty_sound; assumption ]. }
        1:{ econstructor.
            1: econstructor; [ constructor | constructor; apply map.get_put_same | apply not_free_immut_put_ty2; eassumption ].
            1: constructor; constructor; assumption.
            1: constructor; apply map.get_put_same. } }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        pose proof (rows_int_key _ _ _ _ _ _ _ _ H_Gs H_Ge H_str H_env H_l H_a E_l) as H_rows.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_tlo) as H_ilo.
        pose proof (bound_ty_int _ _ _ _ _ H_Gs H_Ge H_str H_env H_thi) as H_ihi.
        set (LO := interp_expr store env (bound lo)). set (HI := interp_expr store env (bound hi)).
        set (K := interp_expr store env k).
        rewrite (interp_filter_bag_in _ _ _ _ _ _ _
                   (fun v => in_key_range LO HI (row_key a v) && value_eqb (row_key b v) K) vs E_l).
        2:{ intros v H_in. destruct (H_rows v H_in) as [ _ [ z H_z ] ].
            cbn [interp_expr]. rewrite (interp_range_cond _ _ _ _ _ _ _ z) by assumption.
            unfold get_local. rewrite map.get_put_same, <- not_free_immut_put_sem by exact H_kx. fold K.
            reflexivity. }
        unfold nest_lookup. rewrite interp_EFlatmap_Bag.
        change (interp_expr store env (EUnop ODictValues ?u)) with (interp_unop ODictValues (interp_expr store env u)).
        change (interp_expr store env (ETernop ODictRange ?u ?w ?y))
          with (interp_ternop ODictRange (interp_expr store env u) (interp_expr store env w) (interp_expr store env y)).
        rewrite interp_nest_fold, E_l. fold LO HI.
        unfold nest_of. cbn [dict_of]. destruct (fold_dict_step_sorted (row_key a) vs) as (d0 & E0 & _). rewrite E0.
        cbn [interp_ternop interp_unop]. f_equal. apply Permutation_list_to_bag_eq.
        eapply perm_trans; [ apply Permutation_flat_map, list_to_bag_to_list_Permutation | ].
        rewrite <- filter_filter_and.
        eapply perm_trans; [ | apply Permutation_filter; [ intros; reflexivity | ];
                               apply (fold_dict_step_rows a); apply fold_dict_step_filter; exact E0 ].
        unfold dict_range. rewrite <- map_vals_filter, map_snd_map_vals, !flat_map_map_comp, <- flat_map_filter.
        apply flat_map_Permutation_ext. intros [ kB B ] _. cbn [snd].
        cbn [interp_expr interp_binop]. unfold get_local. rewrite map.get_put_same, <- not_free_immut_put_sem by exact H_kd.
        fold K. pose proof (inner_bucket b B K) as H_B. unfold inner_of in *. cbn [dict_of] in *.
        destruct (fold_dict_step_sorted (row_key b) (bag_rows B)) as (D & E & _). rewrite E in *.
        cbn [interp_binop]. unfold bucket in H_B.
        destruct (dict_lookup K D) as [ w | ]; cbn [interp_atom].
        1:{ rewrite map.get_put_same, H_B. apply list_to_bag_to_list_Permutation. }
        1:{ injection H_B as H_B'. eapply perm_trans; [ | apply list_to_bag_to_list_Permutation ].
            rewrite <- H_B'. apply Permutation_refl. } }
  Qed.
  Definition has_nest_range (ictx : list invariant) (e : expr) : bool :=
    match range_read_of e with
    | Some (a, l, _, _) => match nest_aux ictx a l with Some _ => true | None => false end
    | None => false
    end.

  Definition nest_range_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if has_nest_range ictx e then nest_range_head ictx e else e.

  Theorem nest_range_rule_sound : expr_rule_ictx_sound (locals := locals) nest_range_rule.
  Proof.
    apply (gated_dep_expr_rule_ictx_sound (fun ictx _ e => has_nest_range ictx e) nest_range_head).
    intros ictx Gstore Genv e t H_Gs H_Ge H_ictx _ H_e. unfold nest_range_head.
    destruct (range_read_of e) as [ [ [ [ a l ] lo ] hi ] | ] eqn:E; [ | split; [ exact H_e | reflexivity ] ].
    destruct (nest_aux ictx a l) as [ [ b aux ] | ] eqn:E_aux; [ | split; [ exact H_e | reflexivity ] ].
    apply range_read_of_spec in E as (x & t1 & t2 & -> & H_lo & H_hi & H_some).
    destruct (nest_range_correct Gstore Genv a b l lo hi x t1 t2 t) as [ H_ty H_sem ]; try assumption.
    1:{ intros rt H_l. destruct (nest_aux_correct _ _ _ _ _ _ _ _ H_ictx E_aux H_l) as (ka & kb & _ & H_b & _).
        eauto. }
    split; [ exact H_ty | intros; apply H_sem; assumption ].
  Qed.

  Definition has_nest_lookup (ictx : list invariant) (e : expr) : bool :=
    match nest_lookup_of e with
    | Some (a, b, l, _, _, _) => match nest_aux ictx a l with Some (b', _) => String.eqb b b' | None => false end
    | None => false
    end.

  Definition nest_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if has_nest_lookup ictx e then nest_lookup_head ictx e else e.

  Theorem nest_lookup_rule_sound : expr_rule_ictx_sound (locals := locals) nest_lookup_rule.
  Proof.
    apply (gated_dep_expr_rule_ictx_sound (fun ictx _ e => has_nest_lookup ictx e) nest_lookup_head).
    intros ictx Gstore Genv e t H_Gs H_Ge H_ictx _ H_e. unfold nest_lookup_head.
    destruct (nest_lookup_of e) as [ [ [ [ [ [ a b ] l ] lo ] hi ] k ] | ] eqn:E;
      [ | split; [ exact H_e | reflexivity ] ].
    destruct (nest_aux ictx a l) as [ [ b' aux ] | ] eqn:E_aux; [ | split; [ exact H_e | reflexivity ] ].
    destruct (String.eqb b b'); [ | split; [ exact H_e | reflexivity ] ].
    apply nest_lookup_of_spec in E as (x & t1 & t2 & -> & H_lo & H_hi & H_some & H_kx & H_kd).
    destruct (nest_lookup_correct Gstore Genv a b l lo hi k x t1 t2 t) as [ H_ty H_sem ]; try assumption.
    split; [ exact H_ty | intros; apply H_sem; assumption ].
  Qed.
End WithMap.
