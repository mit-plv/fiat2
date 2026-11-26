Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.FlatmapForms fiat2.KeyForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Permutation Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A row agreeing with given values on several attributes is a row whose key
   on those attributes is the record of the values:
   x.a1 = k1 && ... && x.an = kn  ~>  {a1: x.a1, ..., an: x.an} = {a1: k1, ..., an: kn} *)

Fixpoint key_conj_of (x : string) (p : expr) : option (list (string * expr)) :=
  match p with
  | EBinop OAnd (EBinop OEq (EAccess (EVar x1) a) k) rest =>
      if String.eqb x x1 then option_map (cons (a, k)) (key_conj_of x rest) else None
  | EBinop OEq (EAccess (EVar x1) a) k => if String.eqb x x1 then Some [(a, k)] else None
  | _ => None
  end.

Definition key_record_of (e : expr) : option (string * list (string * expr)) :=
  match e with
  | EBinop OAnd (EBinop OEq (EAccess (EVar x) _) _) _ =>
      match key_conj_of x e with
      | Some ps => if names_nodup (List.map fst ps) then Some (x, ps) else None
      | None => None
      end
  | _ => None
  end.

Definition key_record_cond (p : expr) : expr :=
  match key_record_of p with
  | Some (x, ps) => EBinop OEq (key_at (List.map fst ps) (EVar x)) (key_val ps)
  | None => p
  end.

(* Only a whole condition, since the rewrite goes bottom up *)
Definition key_record_head (e : expr) : expr :=
  match e with
  | EIf p e1 e2 => EIf (key_record_cond p) e1 e2
  | _ => e
  end.

Lemma key_conj_of_spec : forall x p ps, key_conj_of x p = Some ps -> p = key_conj x ps /\ ps <> nil.
Proof.
  intros x p. induction p; intros ps H; try discriminate.
  destruct o; try discriminate.
  1:{ destruct p1; try discriminate. destruct o; try discriminate. destruct p1_1; try discriminate.
      destruct p1_1; try discriminate. cbn [key_conj_of] in H.
      destruct (String.eqb x x0) eqn:E; [ | discriminate ]. apply String.eqb_eq in E; subst x0.
      destruct (key_conj_of x p2) as [ ps' | ] eqn:E'; [ | discriminate ]. cbn [option_map] in H. injection H as <-.
      destruct (IHp2 ps' eq_refl) as [ -> H_ne ]. split; [ | discriminate ].
      rewrite key_conj_cons by exact H_ne. reflexivity. }
  1:{ destruct p1; try discriminate. destruct p1; try discriminate. cbn [key_conj_of] in H.
      destruct (String.eqb x x0) eqn:E; [ | discriminate ]. apply String.eqb_eq in E; subst x0.
      injection H as <-. split; [ reflexivity | discriminate ]. }
Qed.

Lemma key_record_of_spec : forall e x ps,
    key_record_of e = Some (x, ps) -> e = key_conj x ps /\ ps <> nil /\ NoDup (List.map fst ps).
Proof.
  unfold key_record_of; intros * H.
  repeat (destruct_match_hyp; try discriminate). injection H as <- <-.
  lazymatch goal with H : key_conj_of _ _ = Some _ |- _ => apply key_conj_of_spec in H as [ -> ? ] end.
  lazymatch goal with H : names_nodup _ = true |- _ => apply names_nodup_NoDup in H end. auto.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.


  Lemma key_conj_ty_inv : forall (Gstore Genv : tenv) x ps,
      ps <> nil -> type_of Gstore Genv (key_conj x ps) TBool ->
      exists rt, map.get Genv x = Some (TRecord rt) /\
                   Forall (fun p => access_record rt (fst p) = Success (get_attr_type rt (fst p)) /\
                                      type_of Gstore Genv (snd p) (get_attr_type rt (fst p))) ps.
  Proof.
    induction ps as [ | [ a k ] ps IH ]; intros H_ne H; [ contradiction | ].
    assert (H_eq : type_of Gstore Genv (EBinop OEq (EAccess (EVar x) a) k) TBool ->
                             exists rt, map.get Genv x = Some (TRecord rt) /\
                                          access_record rt a = Success (get_attr_type rt a) /\
                                          type_of Gstore Genv k (get_attr_type rt a)).
    1:{ intros H'. inversion H'; subst.
        lazymatch goal with H : type_of_binop OEq _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EAccess _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : access_record _ _ = Success _ |- _ => rename H into E end.
        eexists; split; [ eassumption | ].
        unfold get_attr_type; rewrite E; auto. }
    destruct ps as [ | p ps ].
    1:{ destruct (H_eq H) as (rt & H_x & H_a & H_k). exists rt. split; [ exact H_x | ]. repeat constructor; assumption. }
    rewrite key_conj_cons in H by discriminate. inversion H; subst.
    lazymatch goal with H : type_of_binop OAnd _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H1 : type_of _ _ (EBinop OEq (EAccess _ a) _) _, H2 : type_of _ _ _ TBool |- _ =>
      destruct (H_eq H1) as (rt & H_x & H_a & H_k); change (type_of Gstore Genv (key_conj x (p :: ps)) TBool) in H2;
      destruct (IH ltac:(discriminate) H2) as (rt' & H_x' & H_rest)
    end.
    rewrite H_x in H_x'. injection H_x' as <-. exists rt. split; [ exact H_x | ]. constructor; [ split; assumption | exact H_rest ].
  Qed.

  Lemma key_record_cond_sound : expr_transf_sound (locals := locals) key_record_cond.
  Proof.
    unfold expr_transf_sound, key_record_cond; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (key_record_of e) as [ [ x ps ] | ] eqn:E; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply key_record_of_spec in E as (-> & H_ne & H_nd).
    assert (E_t : t = TBool).
    1:{ destruct ps as [ | [ a k ] [ | p ps ] ]; [ contradiction | | ];
          [ | rewrite key_conj_cons in H_e by discriminate ]; inversion H_e; subst;
          lazymatch goal with H : type_of_binop _ _ _ _ |- _ => inversion H; subst; reflexivity end. }
    subst t. destruct (key_conj_ty_inv _ _ _ _ H_ne H_e) as (rt & H_x & H_ps).
    split.
    1:{ assert (H_k : key_ok rt (List.map fst ps)).
        1:{ split; [ destruct ps; [ contradiction | discriminate ] | split; [ exact H_nd | ] ].
            rewrite Forall_map. eapply Forall_impl; [ | exact H_ps ]. intros p [ H_a _ ].
            apply access_record_sound in H_a. apply in_map with (f := fst) in H_a. exact H_a. }
        apply TyEBinop with (t1 := key_ty rt (List.map fst ps)) (t2 := key_ty rt (List.map fst ps)); [ constructor | | ].
        1: apply key_at_ty; assumption.
        destruct ps as [ | [ a k ] [ | p ps ] ]; [ contradiction | inversion H_ps; subst; apply H1 | ].
        cbn [key_val]. set (ps' := (a, k) :: p :: ps) in *. change (key_ty rt (List.map fst ps'))
          with (TRecord (record_sort (List.map (fun c => (c, get_attr_type rt c)) (List.map fst ps')))).
        apply TyERecord with (tl := List.map (fun c => (c, get_attr_type rt c)) (List.map fst ps')).
        1: rewrite map_fst_pairs; reflexivity.
        2: apply Permuted_record_sort.
        2: rewrite map_fst_pairs; exact H_nd.
        2: apply StronglySorted_record_sort.
        rewrite !map_map. clearbody ps'. clear - H_ps. induction H_ps as [ | p ps' [ _ H_p ] _ IH ]; cbn [List.map]; constructor; assumption. }
    1:{ intros store env H_str H_env.
        rewrite interp_key_conj by exact H_ne. cbn [interp_expr interp_binop].
        rewrite interp_key_at_local, interp_key_val. f_equal. unfold row_key_on. rewrite map_map.
        destruct (value_eqb _ _) eqn:E_v; symmetry.
        1:{ apply value_eqb_eq in E_v. apply key_of_pairs_inj in E_v; [ | rewrite map_map; exact H_nd | rewrite !map_map; reflexivity ].
            apply (map_pairs_eq_iff _ fst) in E_v. exact E_v. }
        1:{ apply Bool.not_true_iff_false. intros H. apply (map_pairs_eq_iff _ fst) in H.
            apply value_eqb_neq in E_v. apply E_v. rewrite H. reflexivity. } }
  Qed.

  Theorem key_record_head_sound : expr_transf_sound (locals := locals) key_record_head.
  Proof.
    unfold expr_transf_sound, key_record_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct e; try (split; [ exact H_e | intros; reflexivity ]).
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ e1 TBool |- _ => destruct (key_record_cond_sound _ _ _ _ H_Gs H_Ge H) as [ H_c E_c ] end.
    split; [ constructor; assumption | ].
    intros store env H_str H_env. cbn [interp_expr]. rewrite E_c by assumption. reflexivity.
  Qed.
End WithMap.
