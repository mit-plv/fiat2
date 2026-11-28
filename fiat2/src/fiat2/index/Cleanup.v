Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.FlatmapForms fiat2.KeyForms fiat2.constraint.KeyCheck
  fiat2.index.IndexUtils fiat2.index.UniqueIndex fiat2.index.DictIndex.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* Rewrites that save a constant amount of work in what the index rules produce *)

Fixpoint distinct (l : list string) : bool :=
  match l with
  | nil => true
  | a :: l => negb (existsb (String.eqb a) l) && distinct l
  end.

(* A record whose attribute attr is e *)
Definition field_is (attr : string) (new e : expr) : bool :=
  match new with
  | ERecord fs =>
      match access_record fs attr with
      | Success e' => expr_eqb e' e && distinct (List.map fst fs)
      | Failure _ => false
      end
  | _ => false
  end.

(* A record that copies attr from the row bound to x *)
Definition keeps_attr (x attr : string) (new : expr) : bool := field_is attr new (EAccess (EVar x) attr).

Definition keeps_key (x : string) (ks : list string) (new : expr) : bool := forallb (fun a => keeps_attr x a new) ks.

(* A fold over the rows of a probe, which has at most one *)
Definition single_row_head (e : expr) : expr :=
  match e with
  | EFold (ESort LikeBag (EOptMatch s (EAtom (AEmptyBag _)) r (EBinop OBagInsert (EAtom (AEmptyBag _)) (EVar r'))))
      d x y body =>
      if String.eqb r r' && negb (free_immut_in x d) then EOptMatch s d x (ELet d y body) else e
  | _ => e
  end.

(* The same, over the rows of a probe as a list *)
Definition single_list_row_head (e : expr) : expr :=
  match e with
  | EFold (EOptMatch s (EAtom (ANil _)) r (EBinop OCons (EVar r') (EAtom (ANil _)))) d x y body =>
      if String.eqb r r' && negb (free_immut_in x d) then EOptMatch s d x (ELet d y body) else e
  | _ => e
  end.

(* A let whose variable is unused *)
Definition unused_let_head (e : expr) : expr :=
  match e with
  | ELet _ x body => if free_immut_in x body then e else body
  | _ => e
  end.

(* A match on an option that rebuilds it *)
Definition some_id_head (e : expr) : expr :=
  match e with
  | EOptMatch s (EAtom (ANone _)) x (EUnop OSome (EVar x')) => if String.eqb x x' then s else e
  | _ => e
  end.

Definition keep_key_rows_of (e : expr) : option (expr * expr * list string * string * expr) :=
  match e with
  | EFold rows (EFold _ d _ _ _) _ _ (ELet (ELet _ x new) _ (ETernop _ _ kx _)) =>
      match key_at_of "_tup" kx with
      | Some ks =>
          if expr_eqb e (EFold rows (EFold rows d "_tup" "_acc" (uniq_remove_body ks)) "_tup" "_acc"
                           (uniq_insert_body ks x new))
             && keeps_key x ks new && negb (String.eqb x "_tup") && negb (String.eqb x "_acc")
             && negb (free_immut_in "_tup" new) && negb (free_immut_in "_acc" new)
          then Some (rows, d, ks, x, new) else None
      | None => None
      end
  | _ => None
  end.

(* Rows taken out of a unique index and put back under the same keys need only be put back *)
Definition keep_key_rows_head (e : expr) : expr :=
  match keep_key_rows_of e with
  | Some (rows, d, ks, x, new) => EFold rows d "_tup" "_acc" (uniq_insert_body ks x new)
  | None => e
  end.

Definition same_bucket_body (attr x : string) (new : expr) : expr :=
  ETernop OInsert (EVar "_acc") (EAccess (EVar "_tup") attr)
    (EBinop OBagInsert
       (EOptMatch (EBinop OLookup (EVar "_acc") (EAccess (EVar "_tup") attr)) (EAtom (AEmptyBag None)) "_b"
          (EBinop OBagDiff (EVar "_b") (EBinop OBagInsert (EAtom (AEmptyBag None)) (EVar "_tup"))))
       (ELet (EVar "_tup") x new)).

Definition same_bucket_of (e : expr) : option (string * string * expr) :=
  match e with
  | ELet _ _ (ELet (ELet _ x new) _ (ETernop _ _ (EAccess _ attr) _)) =>
      if expr_eqb e (dict_update_body attr x new)
         && keeps_attr x attr new && negb (String.eqb x "_tup") && negb (String.eqb x "_acc")
         && negb (free_immut_in "_tup" new) && negb (free_immut_in "_acc" new)
      then Some (attr, x, new) else None
  | _ => None
  end.

(* A row moved within its bucket is replaced there, without the bucket leaving the index *)
Definition same_bucket_head (e : expr) : expr :=
  match same_bucket_of e with
  | Some (attr, x, new) => same_bucket_body attr x new
  | None => e
  end.

(* The row bound to r, changed by new and put into the unique index acc under its key on ks *)
Definition insert_new_of (rest : expr) : option (string * string * expr * string * string * list string) :=
  match rest with
  | ELet (ELet (EVar r) x new) tup (ETernop OInsert (EVar acc) kx (EVar tup2)) =>
      match key_at_of tup kx with
      | Some ks => if String.eqb tup tup2 then Some (r, x, new, tup, acc, ks) else None
      | None => None
      end
  | _ => None
  end.

Definition keep_key_ok (acc : string) (rest : expr) : option (string * list string) :=
  match insert_new_of rest with
  | Some (r, x, new, tup, acc', ks) =>
      if String.eqb acc acc' && negb (String.eqb acc tup) && negb (String.eqb r acc) && negb (String.eqb x acc)
         && negb (free_immut_in acc new) && keeps_key x ks new
      then Some (r, ks) else None
  | None => None
  end.

Definition keep_key_of (e : expr) : option (expr * string * expr) :=
  match e with
  | ELet (EBinop ODelete d kr) acc rest =>
      match keep_key_ok acc rest with
      | Some (r, ks) => if expr_eqb kr (key_at ks (EVar r)) then Some (d, acc, rest) else None
      | None => None
      end
  | _ => None
  end.

Definition keep_new_key_of (e : expr) : option (expr * string * expr) :=
  match e with
  | ELet (EBinop ODelete d k) acc (ELet row tup (ETernop OInsert (EVar acc') (EAccess (EVar tup1) attr) (EVar tup2))) =>
      if String.eqb acc acc' && String.eqb tup tup1 && String.eqb tup tup2 && negb (String.eqb acc tup)
         && negb (free_immut_in acc row) && negb (free_immut_in acc k) && field_is attr row k
      then Some (d, acc, ELet row tup (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar tup))) else None
  | _ => None
  end.

(* A row taken out of a unique index by its key and put back under the same key need only be put back *)
Definition keep_key_head (e : expr) : expr :=
  match keep_key_of e with
  | Some (d, acc, rest) => ELet d acc rest
  | None =>
      match keep_new_key_of e with
      | Some (d, acc, rest) => ELet d acc rest
      | None => e
      end
  end.

(* The stored unique index on ks, as a path in the store *)
Definition uniq_stored (ictx : list invariant) (d : expr) (ks : list string) : bool :=
  existsb (fun i => match i with
                    | IndexInv tbl _ aux_path h ti =>
                        match uniq_fold_of ti with
                        | Some (ks', EVar h') =>
                            names_eqb ks ks' && String.eqb h h' && expr_eqb d (access_path (ELoc tbl) aux_path)
                        | _ => false
                        end
                    | _ => false
                    end) ictx.

Definition keep_probed_key_ok (ictx : list invariant) (e : expr) : bool :=
  match e with
  | EOptMatch (EBinop OLookup d k) _ r (ELet (EBinop ODelete d' k') acc rest) =>
      match keep_key_ok acc rest with
      | Some (r', ks) =>
          expr_eqb d d' && expr_eqb k k' && String.eqb r r' && negb (free_immut_in r d) && negb (free_immut_in r k)
          && uniq_stored ictx d ks
      | None => false
      end
  | _ => false
  end.

(* The row a unique index finds under a key has that key, so taking it out and putting it back under
   its own key need only put it back *)
Definition keep_probed_key_head (e : expr) : expr :=
  match e with
  | EOptMatch s n r (ELet (EBinop ODelete d _) acc rest) => EOptMatch s n r (ELet d acc rest)
  | _ => e
  end.

Fixpoint is_store_path (e : expr) : bool :=
  match e with
  | ELoc _ => true
  | EAccess e _ => is_store_path e
  | _ => false
  end.

Definition reuse_lookup_of (e : expr) : option (expr * expr * string * expr * string * expr) :=
  match e with
  | EOptMatch s n r (ELet (EOptMatch s' _ r' e') y body) =>
      match s with
      | EBinop OLookup d _ =>
          if expr_eqb s' s && String.eqb r r' && is_store_path d && negb (free_immut_in r s)
          then Some (s, n, r, e', y, body) else None
      | _ => None
      end
  | _ => None
  end.

(* A lookup repeated where the first one has already bound its result *)
Definition reuse_lookup_head (e : expr) : expr :=
  match reuse_lookup_of e with
  | Some (s, n, r, e', y, body) => EOptMatch s n r (ELet e' y body)
  | None => e
  end.

Lemma distinct_NoDup : forall l, distinct l = true -> NoDup l.
Proof.
  induction l as [ | a l IH ]; cbn [distinct]; intros H; [ constructor | ].
  apply Bool.andb_true_iff in H as [ H_a H_l ]. constructor; [ | apply IH, H_l ].
  intros H_in. apply Bool.negb_true_iff in H_a. rewrite <- Bool.not_true_iff_false in H_a. apply H_a.
  apply existsb_exists. exists a. split; [ exact H_in | apply String.eqb_refl ].
Qed.

Lemma access_record_map : forall A B (f : A -> B) fs a v,
    access_record fs a = Success v ->
    access_record (List.map (fun '(s, e) => (s, f e)) fs) a = Success (f v).
Proof.
  induction fs as [ | [ s e ] fs IH ]; cbn [access_record List.map]; intros * H; [ discriminate | ].
  destruct (String.eqb a s); [ injection H as <-; reflexivity | apply IH, H ].
Qed.

Lemma sorted_dict_wf : forall l : list (value * value),
    NoDup (List.map fst l) -> StronglySorted (fun p p' : value * value => is_true (dict_entry_leb p p')) l -> dict_wf l.
Proof.
  induction l as [ | [ k v ] l IH ]; cbn [dict_wf]; intros H_nd H_s; [ exact I | ].
  inversion H_nd; subst. apply StronglySorted_inv in H_s as [ H_s H_f ].
  split; [ | apply IH; assumption ].
  intros k' v' H_in. rewrite Forall_forall in H_f. specialize (H_f _ H_in).
  unfold dict_entry_leb, value_leb, leb_from_compare, value_ltb in *. cbn [fst] in *.
  destruct (value_compare k k') eqn:E; try reflexivity; try discriminate.
  apply value_compare_Eq_eq in E; subst k'.
  exfalso. apply H1. apply (in_map fst _ _ H_in).
Qed.

Lemma dict_insert_delete_same : forall k (v : value) d,
    dict_wf d -> dict_insert k v (dict_delete k d) = dict_insert k v d.
Proof.
  intros * H_wf. apply dict_wf_lookup_ext.
  1: apply dict_insert_preserve_dict_wf, dict_delete_preserve_dict_wf, H_wf.
  1: apply dict_insert_preserve_dict_wf, H_wf.
  intros k'. destruct (value_eqb k' k) eqn:E.
  1: apply value_eqb_eq in E; subst k'; rewrite !dict_lookup_insert_same; reflexivity.
  assert (H_ne : k' <> k) by (intro; subst; rewrite value_eqb_refl in E; discriminate).
  rewrite !dict_lookup_insert_diff by exact H_ne. apply dict_lookup_delete_diff, H_ne.
Qed.

Section Folds.
  Variable key : value -> value.
  Variable f : value -> value.

  Lemma lookup_fold_insert : forall k X L,
      dict_lookup k (fold_right (fun v d => dict_insert (key v) (f v) d) X L)
      = match find (fun v => value_eqb (key v) k) L with Some v => Some (f v) | None => dict_lookup k X end.
  Proof.
    induction L as [ | v L IH ]; cbn [fold_right find]; [ reflexivity | ].
    destruct (value_eqb (key v) k) eqn:E.
    1: apply value_eqb_eq in E; subst k; apply dict_lookup_insert_same.
    rewrite dict_lookup_insert_diff; [ exact IH | ].
    intro H; subst; rewrite value_eqb_refl in E; discriminate.
  Qed.

  Lemma fold_delete_wf : forall X L, dict_wf X -> dict_wf (fold_right (fun v d => dict_delete (key v) d) X L).
  Proof.
    induction L; intros; cbn [fold_right]; [ assumption | apply dict_delete_preserve_dict_wf; auto ].
  Qed.

  Lemma fold_insert_wf : forall X L, dict_wf X -> dict_wf (fold_right (fun v d => dict_insert (key v) (f v) d) X L).
  Proof.
    induction L; intros; cbn [fold_right]; [ assumption | apply dict_insert_preserve_dict_wf; auto ].
  Qed.

  Lemma lookup_fold_delete : forall k X L,
      dict_wf X ->
      dict_lookup k (fold_right (fun v d => dict_delete (key v) d) X L)
      = match find (fun v => value_eqb (key v) k) L with Some _ => None | None => dict_lookup k X end.
  Proof.
    induction L as [ | v L IH ]; cbn [fold_right find]; intros H_wf; [ reflexivity | ].
    destruct (value_eqb (key v) k) eqn:E.
    1: apply value_eqb_eq in E; subst k; apply dict_lookup_delete_same, fold_delete_wf, H_wf.
    rewrite dict_lookup_delete_diff; [ exact (IH H_wf) | ].
    intro H; subst; rewrite value_eqb_refl in E; discriminate.
  Qed.

  Lemma fold_insert_delete : forall X L,
      dict_wf X ->
      fold_right (fun v d => dict_insert (key v) (f v) d) (fold_right (fun v d => dict_delete (key v) d) X L) L
      = fold_right (fun v d => dict_insert (key v) (f v) d) X L.
  Proof.
    intros * H_wf. apply dict_wf_lookup_ext; [ apply fold_insert_wf, fold_delete_wf, H_wf | apply fold_insert_wf, H_wf | ].
    intros k. rewrite !lookup_fold_insert, lookup_fold_delete by exact H_wf.
    destruct (find _ L); reflexivity.
  Qed.
End Folds.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma field_is_sound : forall attr new e (store env : locals),
      field_is attr new e = true -> row_key attr (interp_expr store env new) = interp_expr store env e.
  Proof.
    unfold field_is; intros * H. destruct new; try discriminate.
    destruct (access_record l attr) as [ e' | ] eqn:E; [ | discriminate ].
    apply Bool.andb_true_iff in H as [ H_e H_nd ]. apply expr_eqb_true in H_e; subst e'.
    apply distinct_NoDup in H_nd as H_nd'.
    cbn [interp_expr row_key].
    assert (H_fst : List.map fst (List.map (fun '(s, e) => (s, interp_expr store env e)) l) = List.map fst l)
      by (rewrite map_map; apply map_ext; intros [ ? ? ]; reflexivity).
    rewrite record_proj_record_sort.
    2: rewrite H_fst; exact H_nd'.
    2: rewrite H_fst; apply (in_map fst _ _ (access_record_sound _ _ _ _ E)).
    unfold record_proj.
    rewrite (access_record_map _ _ (interp_expr store env) _ _ _ E). reflexivity.
  Qed.

  Lemma keeps_attr_sound : forall x attr new (store env : locals) v,
      keeps_attr x attr new = true -> map.get env x = Some v ->
      row_key attr (interp_expr store env new) = row_key attr v.
  Proof.
    unfold keeps_attr; intros * H H_x. rewrite (field_is_sound _ _ _ store env H). apply interp_row_key, H_x.
  Qed.

  Lemma keeps_key_sound : forall x ks new (store env : locals) v,
      keeps_key x ks new = true -> map.get env x = Some v ->
      row_key_on ks (interp_expr store env new) = row_key_on ks v.
  Proof.
    unfold keeps_key, row_key_on; intros * H H_x. rewrite forallb_forall in H. f_equal.
    apply map_ext_in. intros a H_a. f_equal. apply (keeps_attr_sound x a new store env v (H a H_a) H_x).
  Qed.

  Lemma typed_dict : forall (Gstore Genv : tenv) e dk kt vt (store env : locals),
      tenv_wf Gstore -> tenv_wf Genv -> locals_wf Gstore store -> locals_wf Genv env ->
      type_of Gstore Genv e (TDict dk kt vt) ->
      exists d, interp_expr store env e = VDict d /\ dict_wf d.
  Proof.
    intros * H_Gs H_Ge H_str H_env H_e.
    pose proof (type_sound _ _ _ _ H_e H_Gs H_Ge _ _ H_str H_env) as H_v.
    inversion H_v; subst. eexists; split; [ reflexivity | apply sorted_dict_wf; assumption ].
  Qed.

  Theorem single_row_head_sound : expr_transf_sound (locals := locals) single_row_head.
  Proof.
    unfold expr_transf_sound, single_row_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    repeat match goal with
      | |- context [ match ?e with _ => _ end ] => is_var e; destruct e; try (split; [ exact H_e | intros; reflexivity ])
      end.
    lazymatch goal with
    | |- context [ String.eqb ?r ?r' && negb (free_immut_in ?x ?d) ] =>
        destruct (String.eqb r r') eqn:E_r; [ | split; [ exact H_e | intros; reflexivity ] ];
        destruct (free_immut_in x d) eqn:E_x; [ split; [ exact H_e | intros; reflexivity ] | ];
        apply String.eqb_eq in E_r; subst r'
    end.
    cbn [andb negb].
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (ESort _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EOptMatch _ _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OBagInsert _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OBagInsert _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ ?r _) ?r = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    split.
    1:{ econstructor; [ eassumption | eassumption | ].
        econstructor; [ apply not_free_immut_put_ty2; eassumption | eassumption ]. }
    1:{ intros store env H_str H_env.
        rewrite interp_EFold.
        lazymatch goal with
        | |- context [ interp_expr store env (ESort LikeBag (EOptMatch ?s _ _ _)) ] =>
            cbn [interp_expr interp_atom]; destruct (interp_expr store env s) as [ | | | [ w0 | ] | | | | | | ];
            try reflexivity
        end.
        unfold get_local; rewrite map.get_put_same. cbn [interp_binop bag_insert bag_to_list].
        cbn [repeat app fold_right].
        rewrite <- (not_free_immut_put_sem _ _ _ _ _ E_x). reflexivity. }
  Qed.

  Theorem single_list_row_head_sound : expr_transf_sound (locals := locals) single_list_row_head.
  Proof.
    unfold expr_transf_sound, single_list_row_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    repeat match goal with
      | |- context [ match ?e with _ => _ end ] => is_var e; destruct e; try (split; [ exact H_e | intros; reflexivity ])
      end.
    lazymatch goal with
    | |- context [ String.eqb ?r ?r' && negb (free_immut_in ?x ?d) ] =>
        destruct (String.eqb r r') eqn:E_r; [ | split; [ exact H_e | intros; reflexivity ] ];
        destruct (free_immut_in x d) eqn:E_x; [ split; [ exact H_e | intros; reflexivity ] | ];
        apply String.eqb_eq in E_r; subst r'
    end.
    cbn [andb negb].
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (EOptMatch _ _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ ?r _) ?r = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    split.
    1:{ econstructor; [ eassumption | eassumption | ].
        econstructor; [ apply not_free_immut_put_ty2; eassumption | eassumption ]. }
    1:{ intros store env H_str H_env.
        rewrite interp_EFold.
        lazymatch goal with
        | |- context [ interp_expr store env (EOptMatch ?s _ _ _) ] =>
            cbn [interp_expr interp_atom]; destruct (interp_expr store env s) as [ | | | [ w0 | ] | | | | | | ];
            try reflexivity
        end.
        unfold get_local; rewrite map.get_put_same. cbn [interp_binop fold_right].
        rewrite <- (not_free_immut_put_sem _ _ _ _ _ E_x). reflexivity. }
  Qed.

  Theorem unused_let_head_sound : expr_transf_sound (locals := locals) unused_let_head.
  Proof.
    unfold expr_transf_sound, unused_let_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct e; try (split; [ exact H_e | intros; reflexivity ]).
    destruct (free_immut_in x e2) eqn:E_x; [ split; [ exact H_e | intros; reflexivity ] | ].
    inversion H_e; subst. split.
    1: eapply not_free_immut_put_ty; eassumption.
    1: intros store env _ _; cbn [interp_expr]; rewrite <- (not_free_immut_put_sem _ _ _ _ _ E_x); reflexivity.
  Qed.

  Theorem some_id_head_sound : expr_transf_sound (locals := locals) some_id_head.
  Proof.
    unfold expr_transf_sound, some_id_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    repeat match goal with
      | |- context [ match ?e with _ => _ end ] => is_var e; destruct e; try (split; [ exact H_e | intros; reflexivity ])
      end.
    destruct (String.eqb x x0) eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply String.eqb_eq in E; subst x0.
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (EUnop OSome _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop OSome _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ ?x _) ?x = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    split; [ assumption | ].
    intros store env H_str H_env.
    lazymatch goal with H : type_of _ _ e1 (TOption _) |- _ =>
      pose proof (type_sound _ _ _ _ H H_Gs H_Ge _ _ H_str H_env) as H_v end.
    cbn [interp_expr interp_atom interp_unop]; inversion H_v; subst; try reflexivity.
    unfold get_local; rewrite map.get_put_same. reflexivity.
  Qed.

  Theorem keep_key_rows_head_sound : expr_transf_sound (locals := locals) keep_key_rows_head.
  Proof.
    unfold expr_transf_sound, keep_key_rows_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (keep_key_rows_of e) as [ [ [ [ [ rows d ] ks ] x ] new ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    assert (E_e : e = EFold rows (EFold rows d "_tup" "_acc" (uniq_remove_body ks)) "_tup" "_acc"
                        (uniq_insert_body ks x new)
            /\ keeps_key x ks new = true /\ x <> "_tup" /\ x <> "_acc"
            /\ free_immut_in "_tup" new = false /\ free_immut_in "_acc" new = false).
    1:{ unfold keep_key_rows_of in E.
        repeat (destruct_match_hyp; try discriminate).
        injection E as <- <- <- <- <-.
        repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
        repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
        repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
        lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H end.
        auto 7. }
    clear E. destruct E_e as (-> & H_k & H_xt & H_xa & H_ft & H_fa).
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (EFold _ _ _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with
    | H_r : type_of _ _ rows (TList ?t1), H_b : type_of _ (map.put (map.put _ "_tup" ?t1) "_acc" _) (uniq_insert_body _ _ _) _,
      H_d : type_of _ _ d _ |- _ =>
        split; [ apply TyEFold with (t1 := t1); [ exact H_r | exact H_d | exact H_b ] | ]
    end.
    intros store env H_str H_env.
    rewrite !interp_EFold.
    destruct (interp_expr store env rows) as [ | | | | L | | | | | ]; try reflexivity.
    assert (H_dict : exists D, interp_expr store env d = VDict D /\ dict_wf D).
    1:{ lazymatch goal with H : type_of _ _ (uniq_remove_body _) _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of_binop ODelete _ _ _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ d (TDict _ _ _) |- _ =>
          exact (typed_dict _ _ _ _ _ _ store env H_Gs H_Ge H_str H_env H) end. }
    destruct H_dict as (D & E_d & H_wf). rewrite E_d.
    set (g := fun w => interp_expr store (map.put env x w) new).
    assert (H_ins : forall X, fold_right (fun w a => interp_expr store (map.put (map.put env "_tup" w) "_acc" a)
                                                     (uniq_insert_body ks x new)) (VDict X) L
                         = VDict (fold_right (fun v d => dict_insert (row_key_on ks v) (g v) d) X L)).
    1:{ intros X. rewrite (fold_right_ext _ _ _ (fun w a => interp_ternop OInsert a (row_key_on ks (g w)) (g w))).
        2: intros w a; apply interp_uniq_insert_body; assumption.
        rewrite (fold_insert_dict ks). f_equal. apply fold_right_ext. intros w a. unfold g.
        rewrite (keeps_key_sound x ks new store (map.put env x w) w H_k (map.get_put_same _ _ _)). reflexivity. }
    rewrite (fold_right_ext _ _ (fun w a => interp_expr store (map.put (map.put env "_tup" w) "_acc" a) (uniq_remove_body ks))
               (fun w a => interp_binop ODelete a (row_key_on ks w))).
    2:{ intros w a. unfold uniq_remove_body. cbn [interp_expr]. unfold get_local.
        rewrite map.get_put_same, (interp_key_at _ _ _ _ w) by (rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
        reflexivity. }
    rewrite (fold_delete_dict ks), !H_ins, fold_insert_delete by exact H_wf. reflexivity.
  Qed.

  Lemma insert_new_of_spec : forall rest r x new tup acc ks,
      insert_new_of rest = Some (r, x, new, tup, acc, ks) ->
      rest = ELet (ELet (EVar r) x new) tup (ETernop OInsert (EVar acc) (key_at ks (EVar tup)) (EVar tup)) /\
        NoDup ks /\ ks <> nil.
  Proof.
    unfold insert_new_of; intros * H. repeat (destruct_match_hyp; try discriminate).
    lazymatch goal with E : key_at_of _ _ = Some _ |- _ => apply key_at_of_spec in E as (-> & ? & ?) end.
    lazymatch goal with E : String.eqb _ _ = true |- _ => apply String.eqb_eq in E; subst end.
    injection H as <- <- <- <- <- <-. auto.
  Qed.

  Lemma keep_key_ok_spec : forall acc rest r ks,
      keep_key_ok acc rest = Some (r, ks) ->
      exists x new tup,
        rest = ELet (ELet (EVar r) x new) tup (ETernop OInsert (EVar acc) (key_at ks (EVar tup)) (EVar tup)) /\
          acc <> tup /\ r <> acc /\ x <> acc /\ free_immut_in acc new = false /\ keeps_key x ks new = true /\
          NoDup ks /\ ks <> nil.
  Proof.
    unfold keep_key_ok; intros * H.
    destruct (insert_new_of rest) as [ [ [ [ [ [ r' x ] new ] tup ] acc' ] ks' ] | ] eqn:E; [ | discriminate ].
    apply insert_new_of_spec in E as (-> & ? & ?).
    destruct (_ && _) eqn:E_c; [ | discriminate ]. injection H as <- <-.
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
    lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
    eexists _, _, _; eauto 9.
  Qed.

  Lemma keep_key_sem : forall acc rest r ks (store env : locals) d k rv D,
      keep_key_ok acc rest = Some (r, ks) -> map.get env r = Some rv ->
      interp_expr store env d = VDict D -> dict_wf D -> interp_expr store env k = row_key_on ks rv ->
      interp_expr store env (ELet (EBinop ODelete d k) acc rest) = interp_expr store env (ELet d acc rest).
  Proof.
    intros * H H_r E_d H_wf E_k.
    apply keep_key_ok_spec in H as (x & new & tup & -> & H_at & H_ra & H_xa & H_fa & H_k & _).
    assert (H_rest : forall A, interp_expr store (map.put env acc A)
                                 (ELet (ELet (EVar r) x new) tup (ETernop OInsert (EVar acc) (key_at ks (EVar tup)) (EVar tup)))
                               = interp_ternop OInsert A (row_key_on ks rv) (interp_expr store (map.put env x rv) new)).
    1:{ intros A.
        change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
        change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
        cbn [interp_expr]. erewrite interp_key_at by apply map.get_put_same. unfold get_local.
        rewrite map.get_put_diff with (k' := acc) by congruence. rewrite H_r.
        rewrite (Properties.map.put_put_diff _ acc x) by congruence.
        rewrite <- (not_free_immut_put_sem new acc store _ _ H_fa).
        rewrite map.get_put_same, map.get_put_diff, map.get_put_same by congruence.
        rewrite (keeps_key_sound x ks new store (map.put env x rv) rv H_k (map.get_put_same _ _ _)). reflexivity. }
    change (interp_expr store env (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env y (interp_expr store env e1)) e2).
    rewrite !H_rest. cbn [interp_expr interp_binop]. rewrite E_d, E_k. cbn [interp_ternop].
    rewrite dict_insert_delete_same by exact H_wf. reflexivity.
  Qed.

  Lemma interp_same_bucket_body : forall attr x new (store env : locals) v d,
      map.get env "_tup" = Some v -> map.get env "_acc" = Some (VDict d) ->
      interp_expr store env (same_bucket_body attr x new)
      = VDict (dict_insert (row_key attr v)
                 (interp_binop OBagInsert
                    (match dict_lookup (row_key attr v) d with
                     | Some b => interp_binop OBagDiff b (VBag (bag_insert v nil))
                     | None => VBag nil
                     end)
                    (interp_expr store (map.put env x v) new)) d).
  Proof.
    intros * H_t H_a. unfold same_bucket_body. cbn [interp_expr]. unfold get_local. rewrite H_t, H_a.
    change (match v with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr v).
    cbn [interp_binop interp_atom interp_ternop].
    destruct (dict_lookup (row_key attr v) d); [ | reflexivity ].
    rewrite map.get_put_same, map.get_put_diff, H_t by discriminate. reflexivity.
  Qed.

  Lemma same_bucket_sem : forall attr x new (store env : locals) v d,
      keeps_attr x attr new = true -> x <> "_tup" -> x <> "_acc" ->
      free_immut_in "_tup" new = false -> free_immut_in "_acc" new = false ->
      map.get env "_tup" = Some v -> map.get env "_acc" = Some (VDict d) -> dict_wf d ->
      interp_expr store env (same_bucket_body attr x new) = interp_expr store env (dict_update_body attr x new).
  Proof.
    intros * H_k H_xt H_xa H_ft H_fa H_t H_a H_wf.
    rewrite (interp_same_bucket_body _ _ _ _ _ _ _ H_t H_a).
    assert (E_env : env = map.put (map.put env "_tup" v) "_acc" (VDict d))
      by (rewrite (Properties.map.put_idemp env "_tup" v H_t), (Properties.map.put_idemp env "_acc" _ H_a); reflexivity).
    rewrite E_env at 2. rewrite interp_dict_update_body by assumption.
    set (nv := interp_expr store (map.put env x v) new).
    assert (E_nv : row_key attr nv = row_key attr v) by apply (keeps_attr_sound x attr new store _ v H_k (map.get_put_same _ _ _)).
    unfold dict_remove_step, dict_step, bucket. rewrite E_nv.
    destruct (dict_lookup (row_key attr v) d) as [ b | ] eqn:E_l.
    2: rewrite E_l; reflexivity.
    destruct (value_eqb (interp_binop OBagDiff b (VBag (bag_insert v nil))) (VBag nil)) eqn:E_e.
    1:{ apply value_eqb_eq in E_e. rewrite E_e, dict_lookup_delete_same, dict_insert_delete_same by exact H_wf.
        reflexivity. }
    1:{ rewrite dict_lookup_insert_same, dict_insert_insert_same by exact H_wf. reflexivity. }
  Qed.

  Lemma uniq_stored_sound : forall ictx d ks (store env : locals),
      uniq_stored ictx d ks = true -> holds_all store ictx ->
      exists tv, interp_expr store env d = uniq_of ks tv.
  Proof.
    unfold uniq_stored; intros * H H_h. apply existsb_exists in H as (i & H_in & H_i).
    destruct i; try discriminate.
    lazymatch goal with H : context [ uniq_fold_of ?ti ] |- _ =>
      destruct (uniq_fold_of ti) as [ [ ks' [ ] ] | ] eqn:E; try discriminate end.
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    lazymatch goal with H : names_eqb _ _ = true |- _ => apply names_eqb_eq in H; subst end.
    repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
    lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst end.
    unfold holds_all in H_h. rewrite Forall_forall in H_h.
    rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), (interp_uniq_fold_of _ _ _ _ _ E).
    eexists; reflexivity.
  Qed.

  Lemma store_path_ty_unique : forall e (Gstore G1 G2 : tenv) t1 t2,
      is_store_path e = true -> type_of Gstore G1 e t1 -> type_of Gstore G2 e t2 -> t1 = t2.
  Proof.
    induction e; cbn [is_store_path]; intros * H H1 H2; try discriminate.
    1: inversion H1; inversion H2; congruence.
    inversion H1; inversion H2; subst.
    lazymatch goal with
    | H1 : type_of _ G1 e (TRecord ?tl1), H2 : type_of _ G2 e (TRecord ?tl2) |- _ =>
        pose proof (IHe _ _ _ _ _ H H1 H2) as E; injection E as ->
    end.
    congruence.
  Qed.

  Ltac inv_ty :=
    repeat lazymatch goal with
      | H : type_of _ _ (ELet _ _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (EOptMatch _ _ _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (EBinop _ _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (ETernop _ _ _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H
      | H : type_of_binop _ _ _ _ |- _ => inversion H; subst; clear H
      | H : type_of_ternop _ _ _ _ _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (EAtom _) _ |- _ => inversion H; subst; clear H
      | H : type_of_atom _ _ |- _ => inversion H; subst; clear H
      end.

  Lemma dict_update_body_ty_inv : forall (Gstore Genv : tenv) attr x new t,
      x <> "_acc" -> free_immut_in "_acc" new = false ->
      type_of Gstore Genv (dict_update_body attr x new) t ->
      exists dk kt tr, t = TDict dk kt (TBag tr) /\ map.get Genv "_acc" = Some t /\ map.get Genv "_tup" = Some tr /\
                         type_of Gstore Genv (EAccess (EVar "_tup") attr) kt /\
                         type_of Gstore (map.put Genv x tr) new tr /\ type_wf tr.
  Proof.
    unfold dict_update_body, dict_remove_body, dict_body, key_update_body, key_remove_body, key_body; intros * H_xa H_fa H. inv_ty.
    repeat match goal with
      | H : map.get (map.put _ _ _) _ = _ |- _ =>
          first [ rewrite map.get_put_same in H | rewrite map.get_put_diff in H by discriminate ]
      | H : Some _ = Some _ |- _ => injection H; clear H; intros; subst
      | H1 : map.get Genv ?k = Some _, H2 : map.get Genv ?k = Some _ |- _ => rewrite H1 in H2
      end.
    do 3 eexists. split; [ reflexivity | ]. split; [ eassumption | ]. split; [ eassumption | ].
    split; [ eassumption | ]. split; [ | assumption ].
    lazymatch goal with H : type_of _ (map.put (map.put Genv "_acc" _) x _) new _ |- _ =>
      rewrite Properties.map.put_put_diff in H by congruence; exact (not_free_immut_put_ty _ _ _ _ _ _ H_fa H) end.
  Qed.

  Theorem same_bucket_head_sound : expr_transf_sound (locals := locals) same_bucket_head.
  Proof.
    unfold expr_transf_sound, same_bucket_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (same_bucket_of e) as [ [ [ attr x ] new ] | ] eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    assert (E_e : e = dict_update_body attr x new /\ keeps_attr x attr new = true /\ x <> "_tup" /\ x <> "_acc"
                  /\ free_immut_in "_tup" new = false /\ free_immut_in "_acc" new = false).
    1:{ unfold same_bucket_of in E.
        repeat (destruct_match_hyp; try discriminate).
        injection E as <- <- <-.
        repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
        repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
        repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
        lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H end.
        auto 7. }
    clear E. destruct E_e as (-> & H_k & H_xt & H_xa & H_ft & H_fa).
    destruct (dict_update_body_ty_inv _ _ _ _ _ _ H_xa H_fa H_e) as (dk & kt & tr & -> & H_acc & H_tup & H_key & H_new & H_wf).
    split.
    1:{ unfold same_bucket_body.
        apply TyETernop with (t1 := TDict dk kt (TBag tr)) (t2 := kt) (t3 := TBag tr);
          [ constructor | constructor; exact H_acc | exact H_key | ].
        apply TyEBinop with (t1 := TBag tr) (t2 := tr); [ constructor | | ].
        1:{ apply TyEOptMatch with (t1 := TBag tr).
            1: apply TyEBinop with (t1 := TDict dk kt (TBag tr)) (t2 := kt);
                 [ constructor | constructor; exact H_acc | exact H_key ].
            1: constructor; constructor; exact H_wf.
            apply TyEBinop with (t1 := TBag tr) (t2 := TBag tr); [ constructor | constructor; apply map.get_put_same | ].
            apply TyEBinop with (t1 := TBag tr) (t2 := tr);
              [ constructor | constructor; constructor; exact H_wf | ].
            constructor; rewrite map.get_put_diff by discriminate; exact H_tup. }
        1: apply TyELet with (t1 := tr); [ constructor; exact H_tup | exact H_new ]. }
    1:{ intros store env H_str H_env.
        pose proof (H_env _ _ H_tup) as H_v. destruct (map.get env "_tup") as [ v | ] eqn:E_v; [ | contradiction ].
        pose proof (H_env _ _ H_acc) as H_a. destruct (map.get env "_acc") as [ a | ] eqn:E_a; [ | contradiction ].
        inversion H_a; subst.
        eapply same_bucket_sem; try eassumption. apply sorted_dict_wf; assumption. }
  Qed.

  Lemma keep_key_ty : forall (Gstore Genv : tenv) d k acc rest t,
      type_of Gstore Genv (ELet (EBinop ODelete d k) acc rest) t ->
      type_of Gstore Genv (ELet d acc rest) t /\
        exists dk kt vt, type_of Gstore Genv d (TDict dk kt vt) /\ type_of Gstore Genv k kt.
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (EBinop ODelete _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop ODelete _ _ _ |- _ => inversion H; subst; clear H end.
    split; [ econstructor; eassumption | eauto ].
  Qed.

  Lemma keep_key_of_spec : forall e d acc rest,
      keep_key_of e = Some (d, acc, rest) ->
      exists r ks, e = ELet (EBinop ODelete d (key_at ks (EVar r))) acc rest /\ keep_key_ok acc rest = Some (r, ks).
  Proof.
    unfold keep_key_of; intros * H. repeat (destruct_match_hyp; try discriminate).
    lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H end. subst.
    injection H as <- <- <-. eauto.
  Qed.

  Lemma keep_new_key_of_spec : forall e d acc rest,
      keep_new_key_of e = Some (d, acc, rest) ->
      exists k row tup attr,
        e = ELet (EBinop ODelete d k) acc rest /\
          rest = ELet row tup (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar tup)) /\
          acc <> tup /\ free_immut_in acc row = false /\ free_immut_in acc k = false /\ field_is attr row k = true.
  Proof.
    unfold keep_new_key_of; intros * H. repeat (destruct_match_hyp; try discriminate).
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
    repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
    injection H as <- <- <-. eexists _, _, _, _. eauto 7.
  Qed.

  Lemma keep_new_key_sem : forall d k acc row tup attr (store env : locals) D,
      acc <> tup -> free_immut_in acc row = false -> free_immut_in acc k = false -> field_is attr row k = true ->
      interp_expr store env d = VDict D -> dict_wf D ->
      interp_expr store env
        (ELet (EBinop ODelete d k) acc (ELet row tup (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar tup))))
      = interp_expr store env
          (ELet d acc (ELet row tup (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar tup)))).
  Proof.
    intros * H_at H_fr H_fk H_f E_d H_wf.
    assert (H_rest : forall A, interp_expr store (map.put env acc A)
                                 (ELet row tup (ETernop OInsert (EVar acc) (EAccess (EVar tup) attr) (EVar tup)))
                               = interp_ternop OInsert A (interp_expr store env k) (interp_expr store env row)).
    1:{ intros A.
        change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
        rewrite <- (not_free_immut_put_sem row acc store env A H_fr).
        cbn [interp_expr]. unfold get_local.
        rewrite map.get_put_same, map.get_put_diff, map.get_put_same by congruence.
        change (match interp_expr store env row with VRecord l => record_proj attr l | _ => VUnit end)
          with (row_key attr (interp_expr store env row)).
        rewrite (field_is_sound _ _ _ store env H_f). reflexivity. }
    change (interp_expr store env (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env y (interp_expr store env e1)) e2).
    rewrite !H_rest. cbn [interp_expr interp_binop]. rewrite E_d. cbn [interp_ternop].
    rewrite dict_insert_delete_same by exact H_wf. reflexivity.
  Qed.

  Theorem keep_key_head_sound : expr_transf_sound (locals := locals) keep_key_head.
  Proof.
    unfold expr_transf_sound, keep_key_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (keep_key_of e) as [ [ [ d acc ] rest ] | ] eqn:E.
    2:{ destruct (keep_new_key_of e) as [ [ [ d acc ] rest ] | ] eqn:E'; [ | split; [ exact H_e | intros; reflexivity ] ].
        apply keep_new_key_of_spec in E' as (k & row & tup & attr & -> & -> & H_at & H_fr & H_fk & H_f).
        destruct (keep_key_ty _ _ _ _ _ _ _ H_e) as [ H_ty (dk & kt & vt & H_d & _) ].
        split; [ exact H_ty | ]. intros store env H_str H_env.
        destruct (typed_dict _ _ _ _ _ _ store env H_Gs H_Ge H_str H_env H_d) as (D & E_d & H_wf).
        symmetry. eapply keep_new_key_sem; eassumption. }
    apply keep_key_of_spec in E as (r & ks & -> & E_ok).
    pose proof E_ok as E_ok'. apply keep_key_ok_spec in E_ok' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H_nn).
    destruct (keep_key_ty _ _ _ _ _ _ _ H_e) as [ H_ty (dk & kt & vt & H_d & H_k) ].
    split; [ exact H_ty | ]. intros store env H_str H_env.
    destruct (key_at_var_record _ _ _ _ _ H_nn H_k) as [ rt E_rt ].
    pose proof (H_env _ _ E_rt) as H_rv.
    destruct (map.get env r) as [ rv | ] eqn:E_r; [ | contradiction ].
    destruct (typed_dict _ _ _ _ _ _ store env H_Gs H_Ge H_str H_env H_d) as (D & E_d & H_wf).
    symmetry. apply (keep_key_sem acc rest r ks store env d _ rv D E_ok E_r E_d H_wf).
    apply interp_key_at, E_r.
  Qed.

  Lemma keep_probed_key_ok_spec : forall ictx e,
      keep_probed_key_ok ictx e = true ->
      exists d k n r acc rest ks,
        e = EOptMatch (EBinop OLookup d k) n r (ELet (EBinop ODelete d k) acc rest) /\
          keep_key_ok acc rest = Some (r, ks) /\ free_immut_in r d = false /\ free_immut_in r k = false /\
          uniq_stored ictx d ks = true.
  Proof.
    unfold keep_probed_key_ok; intros * H. repeat (destruct_match_hyp; try discriminate).
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H end.
    repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H end.
    subst. eexists _, _, _, _, _, _, _. eauto 6.
  Qed.

  Definition keep_probed_key_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if keep_probed_key_ok ictx e then keep_probed_key_head e else e.

  Theorem keep_probed_key_rule_sound : ictx_rule_sound (locals := locals) keep_probed_key_rule.
  Proof.
    apply (ictx_gated_rule_sound (fun ictx _ => keep_probed_key_ok ictx)).
    intros * H_Gs H_Ge _ H_ok H_e.
    apply keep_probed_key_ok_spec in H_ok as (d & k & n & r & acc & rest & ks & -> & E_ok & H_fd & H_fk & H_st).
    cbn [keep_probed_key_head].
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (ELet _ _ _) _ |- _ => destruct (keep_key_ty _ _ _ _ _ _ _ H) as [ H_ty _ ] end.
    split; [ econstructor; eassumption | ].
    intros store env H_h H_str H_env.
    change (interp_expr store env (EOptMatch ?e ?e_none ?x ?e_some))
      with (match interp_expr store env e with
            | VOption None => interp_expr store env e_none
            | VOption (Some v) => interp_expr store (map.put env x v) e_some
            | _ => VUnit
            end).
    destruct (interp_expr store env (EBinop OLookup d k)) as [ | | | [ v | ] | | | | | | ] eqn:E_l; try reflexivity.
    destruct (uniq_stored_sound ictx d ks store env H_st H_h) as (tv & E_d).
    cbn [interp_expr] in E_l. rewrite E_d in E_l.
    destruct tv as [ | | | | rows | | | | | ]; cbn [uniq_of interp_binop] in E_l; try discriminate.
    injection E_l as E_l. apply uniq_lookup_Some in E_l as [ _ E_key ].
    symmetry. apply (keep_key_sem acc rest r ks store _ d k v (uniq_entries ks rows) E_ok).
    1: apply map.get_put_same.
    1: rewrite <- (not_free_immut_put_sem d r store env v H_fd), E_d; reflexivity.
    1: apply uniq_entries_wf.
    1: rewrite <- (not_free_immut_put_sem k r store env v H_fk), <- E_key; reflexivity.
  Qed.

  Lemma reuse_lookup_of_spec : forall e s n r e' y body,
      reuse_lookup_of e = Some (s, n, r, e', y, body) ->
      exists d k n', s = EBinop OLookup d k /\ e = EOptMatch s n r (ELet (EOptMatch s n' r e') y body) /\
                       is_store_path d = true /\ free_immut_in r s = false.
  Proof.
    unfold reuse_lookup_of; intros * H. repeat (destruct_match_hyp; try discriminate).
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H end.
    repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H end.
    injection H as <- <- <- <- <- <-. subst. eexists _, _, _. eauto.
  Qed.

  Theorem reuse_lookup_head_sound : expr_transf_sound (locals := locals) reuse_lookup_head.
  Proof.
    unfold expr_transf_sound, reuse_lookup_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (reuse_lookup_of e) as [ [ [ [ [ [ s n ] r ] e' ] y ] body ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply reuse_lookup_of_spec in E as (d & k & n' & -> & -> & H_p & H_f).
    split.
    1:{ inversion H_e; subst.
        lazymatch goal with H : type_of _ _ (ELet _ _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EOptMatch _ _ _ e') _ |- _ => inversion H; subst; clear H end.
        repeat lazymatch goal with H : type_of _ _ (EBinop OLookup _ _) _ |- _ => inversion H; subst; clear H end.
        repeat lazymatch goal with H : type_of_binop OLookup _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with
        | H1 : type_of _ Genv d (TDict _ _ ?t1), H2 : type_of _ (map.put Genv r _) d (TDict _ _ ?t1') |- _ =>
            pose proof (store_path_ty_unique _ _ _ _ _ _ H_p H1 H2) as E_t; injection E_t as <- <- <-
        end.
        lazymatch goal with H : type_of _ (map.put (map.put Genv r _) r _) e' _ |- _ =>
          rewrite Properties.map.put_put_same in H end.
        econstructor; [ econstructor; [ constructor | eassumption | eassumption ] | eassumption | ].
        econstructor; eassumption. }
    1:{ intros store env H_str H_env.
        change (interp_expr store env (EOptMatch ?e ?e_none ?x ?e_some))
          with (match interp_expr store env e with
                | VOption None => interp_expr store env e_none
                | VOption (Some v) => interp_expr store (map.put env x v) e_some
                | _ => VUnit
                end).
        destruct (interp_expr store env (EBinop OLookup d k)) as [ | | | [ v | ] | | | | | | ] eqn:E_l; try reflexivity.
        change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
        f_equal. f_equal.
        change (interp_expr store ?env' (EOptMatch ?e ?e_none ?x ?e_some))
          with (match interp_expr store env' e with
                | VOption None => interp_expr store env' e_none
                | VOption (Some v) => interp_expr store (map.put env' x v) e_some
                | _ => VUnit
                end).
        rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_f), E_l, Properties.map.put_put_same. reflexivity. }
  Qed.
End WithMap.
