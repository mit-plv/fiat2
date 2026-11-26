Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import List String Permutation Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* The key of a row on a list of attributes: the attribute itself for one, and
   the record of them for several. *)

Definition key_at (ks : list string) (r : expr) : expr :=
  match ks with
  | [a] => EAccess r a
  | _ => ERecord (List.map (fun a => (a, EAccess r a)) ks)
  end.

Definition key_of_pairs (qs : list (string * value)) : value :=
  match qs with
  | [(_, v)] => v
  | _ => VRecord (record_sort qs)
  end.

Definition row_key_on (ks : list string) (v : value) : value :=
  key_of_pairs (List.map (fun a => (a, row_key a v)) ks).

Definition key_ty (rt : list (string * type)) (ks : list string) : type :=
  match ks with
  | [a] => get_attr_type rt a
  | _ => TRecord (record_sort (List.map (fun a => (a, get_attr_type rt a)) ks))
  end.

Fixpoint names_nodup (ks : list string) : bool :=
  match ks with
  | nil => true
  | a :: ks => negb (inb String.eqb a ks) && names_nodup ks
  end.

(* Attributes, at least one, each named once, each an attribute of rt *)
Definition key_ok (rt : list (string * type)) (ks : list string) : Prop :=
  ks <> nil /\ NoDup ks /\ Forall (fun a => In a (List.map fst rt)) ks.

Definition key_at_of (x : string) (e : expr) : option (list string) :=
  match e with
  | EAccess (EVar x1) a => if String.eqb x x1 then Some [a] else None
  | ERecord ((_ :: _ :: _) as fs) =>
      if forallb (fun p => expr_eqb (snd p) (EAccess (EVar x) (fst p))) fs && names_nodup (List.map fst fs)
      then Some (List.map fst fs) else None
  | _ => None
  end.

(* x.a1 = k1 && ... && x.an = kn *)
Fixpoint key_conj (x : string) (ps : list (string * expr)) : expr :=
  match ps with
  | nil => EAtom (ABool true)
  | [(a, k)] => EBinop OEq (EAccess (EVar x) a) k
  | (a, k) :: ps => EBinop OAnd (EBinop OEq (EAccess (EVar x) a) k) (key_conj x ps)
  end.

Definition key_val (ps : list (string * expr)) : expr :=
  match ps with
  | [(_, k)] => k
  | _ => ERecord ps
  end.

Fixpoint names_eqb (ks ks' : list string) : bool :=
  match ks, ks' with
  | nil, nil => true
  | a :: ks, a' :: ks' => String.eqb a a' && names_eqb ks ks'
  | _, _ => false
  end.

Lemma names_eqb_eq : forall ks ks', names_eqb ks ks' = true <-> ks = ks'.
Proof.
  induction ks as [ | a ks IH ]; intros [ | a' ks' ]; cbn [names_eqb]; split; intros H; try discriminate; auto.
  1: apply Bool.andb_true_iff in H as [ H1 H2 ]; apply String.eqb_eq in H1; apply IH in H2; subst; reflexivity.
  1: injection H as <- <-; rewrite String.eqb_refl; apply IH; reflexivity.
Qed.

Lemma names_nodup_NoDup : forall ks, names_nodup ks = true <-> NoDup ks.
Proof.
  induction ks as [ | a ks IH ]; cbn [names_nodup].
  1: split; [ constructor | reflexivity ].
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, inb_false_iff, IH. split.
  1: intros [ ? ? ]; constructor; assumption.
  1: intros H; inversion H; auto.
Qed.

Lemma map_fst_pairs : forall A (f : string -> A) ks, List.map fst (List.map (fun a => (a, f a)) ks) = ks.
Proof.
  induction ks; cbn [List.map fst]; congruence.
Qed.

Lemma fields_of_spec : forall x fs,
    forallb (fun p => expr_eqb (snd p) (EAccess (EVar x) (fst p))) fs = true ->
    fs = List.map (fun a => (a, EAccess (EVar x) a)) (List.map fst fs).
Proof.
  induction fs as [ | [ a f ] fs IH ]; cbn [forallb List.map fst snd]; intros H; [ reflexivity | ].
  apply Bool.andb_true_iff in H as [ E1 E2 ]. apply expr_eqb_true in E1. subst. rewrite <- IH by exact E2. reflexivity.
Qed.

Lemma pairs_of_fst_snd : forall A B (g : A -> B) (l : list (A * B)) ks,
    List.map fst l = ks -> List.map snd l = List.map g ks -> l = List.map (fun c => (c, g c)) ks.
Proof.
  induction l as [ | [ c t ] l IH ]; intros [ | d ks ] E1 E2; try discriminate; [ reflexivity | ].
  cbn in *. injection E1 as <- E1. injection E2 as <- E2. f_equal. apply IH; assumption.
Qed.

Lemma key_at_of_spec : forall x e ks,
    key_at_of x e = Some ks -> e = key_at ks (EVar x) /\ NoDup ks /\ ks <> nil.
Proof.
  unfold key_at_of; intros * H.
  destruct e; try discriminate.
  1:{ destruct l as [ | p1 [ | p2 fs ] ]; try discriminate.
      destruct (forallb _ _ && _) eqn:E; [ | discriminate ]. injection H as <-.
      apply Bool.andb_true_iff in E as [ E_f E_nd ]. apply names_nodup_NoDup in E_nd.
      split; [ | split; [ exact E_nd | discriminate ] ].
      transitivity (ERecord (List.map (fun a => (a, EAccess (EVar x) a)) (List.map fst (p1 :: p2 :: fs))));
        [ f_equal; apply fields_of_spec; exact E_f | reflexivity ]. }
  1:{ destruct e; try discriminate. destruct (String.eqb x x0) eqn:E; [ | discriminate ].
      apply String.eqb_eq in E; subst. injection H as <-.
      split; [ reflexivity | split; [ repeat constructor; intros [] | discriminate ] ]. }
Qed.

Lemma key_at_of_key_at : forall x ks, NoDup ks -> ks <> nil -> key_at_of x (key_at ks (EVar x)) = Some ks.
Proof.
  intros * H_nd H_ne. destruct ks as [ | a [ | b ks ] ]; [ contradiction | cbn; rewrite String.eqb_refl; reflexivity | ].
  assert (H_f : forall l, forallb (fun p => expr_eqb (snd p) (EAccess (EVar x) (fst p)))
                           (List.map (fun c => (c, EAccess (EVar x) c)) l) = true)
    by (induction l; [ reflexivity | cbn [List.map forallb fst snd expr_eqb]; rewrite !String.eqb_refl, IHl; reflexivity ]).
  apply names_nodup_NoDup in H_nd. specialize (H_f (a :: b :: ks)).
  change (key_at (a :: b :: ks) (EVar x)) with (ERecord (List.map (fun c => (c, EAccess (EVar x) c)) (a :: b :: ks))).
  unfold key_at_of. rewrite map_fst_pairs.
  change (List.map (fun c => (c, EAccess (EVar x) c)) (a :: b :: ks))
    with ((a, EAccess (EVar x) a) :: (b, EAccess (EVar x) b) :: List.map (fun c => (c, EAccess (EVar x) c)) ks).
  cbn [List.map] in H_f. rewrite H_f, H_nd. reflexivity.
Qed.

Lemma key_conj_cons : forall x a k ps,
    ps <> nil -> key_conj x ((a, k) :: ps) = EBinop OAnd (EBinop OEq (EAccess (EVar x) a) k) (key_conj x ps).
Proof.
  intros * H. destruct ps; [ contradiction | reflexivity ].
Qed.

Lemma record_proj_head : forall (a : string) (v : value) qs, record_proj a ((a, v) :: qs) = v.
Proof.
  intros. unfold record_proj; cbn [access_record]. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma record_proj_tail : forall (a b : string) (v : value) qs, a <> b -> record_proj a ((b, v) :: qs) = record_proj a qs.
Proof.
  intros * H. unfold record_proj; cbn [access_record]. apply String.eqb_neq in H. rewrite H. reflexivity.
Qed.

(* Pairs with the same names, each named once, agreeing on every name, are equal *)
Lemma pairs_ext : forall (qs qs' : list (string * value)),
    NoDup (List.map fst qs) -> List.map fst qs = List.map fst qs' ->
    (forall a, In a (List.map fst qs) -> record_proj a qs = record_proj a qs') -> qs = qs'.
Proof.
  induction qs as [ | [ a v ] qs IH ]; intros [ | [ a' v' ] qs' ] H_nd E H; try discriminate; [ reflexivity | ].
  cbn [List.map fst] in *. injection E as <- E. inversion H_nd as [ | ? ? H_nin H_nd' ]; subst.
  pose proof (H a (or_introl eq_refl)) as E_a. rewrite !record_proj_head in E_a. subst v'.
  f_equal. apply IH; [ exact H_nd' | exact E | ].
  intros b H_b. specialize (H b (or_intror H_b)).
  rewrite !record_proj_tail in H by (intros ->; contradiction). exact H.
Qed.

Lemma record_proj_record_sort' : forall (qs : list (string * value)) a,
    NoDup (List.map fst qs) -> In a (List.map fst qs) -> record_proj a (record_sort qs) = record_proj a qs.
Proof.
  intros * H_nd H_in. unfold record_proj.
  rewrite (NoDup_Permutation_access_record a _ qs (record_sort qs) H_nd H_in (Permuted_record_sort qs)). reflexivity.
Qed.

Lemma record_sort_inj : forall (qs qs' : list (string * value)),
    NoDup (List.map fst qs) -> List.map fst qs = List.map fst qs' -> record_sort qs = record_sort qs' -> qs = qs'.
Proof.
  intros * H_nd E H. apply pairs_ext; [ exact H_nd | exact E | ].
  intros a H_a. rewrite <- (record_proj_record_sort' qs a H_nd H_a), <- (record_proj_record_sort' qs' a), H;
    [ reflexivity | rewrite <- E; exact H_nd | rewrite <- E; exact H_a ].
Qed.

Lemma key_of_pairs_inj : forall (qs qs' : list (string * value)),
    NoDup (List.map fst qs) -> List.map fst qs = List.map fst qs' ->
    key_of_pairs qs = key_of_pairs qs' <-> qs = qs'.
Proof.
  intros * H_nd E. split; [ | intros ->; reflexivity ].
  destruct qs as [ | [ a v ] [ | q2 qs ] ], qs' as [ | [ a' v' ] [ | q2' qs' ] ]; try discriminate; cbn [key_of_pairs].
  1: reflexivity.
  1: cbn in E; injection E as ->; intros ->; reflexivity.
  intros H. injection H as H. apply record_sort_inj; assumption.
Qed.

Lemma map_pairs_eq_iff : forall A (key : A -> string) (ps : list A) (f g : A -> value),
    List.map (fun p => (key p, f p)) ps = List.map (fun p => (key p, g p)) ps <->
      forallb (fun p => value_eqb (f p) (g p)) ps = true.
Proof.
  induction ps as [ | p ps IH ]; intros; cbn [List.map forallb]; [ split; reflexivity | ].
  rewrite Bool.andb_true_iff, <- IH. split.
  1: intros H; injection H as H1 H2; rewrite H1, value_eqb_refl; auto.
  1: intros [ H1 H2 ]; apply value_eqb_eq in H1; rewrite H1, H2; reflexivity.
Qed.

Lemma row_key_on_eqb : forall ks v w,
    NoDup ks -> value_eqb (row_key_on ks v) (row_key_on ks w) = forallb (fun a => value_eqb (row_key a v) (row_key a w)) ks.
Proof.
  intros * H_nd. unfold row_key_on. destruct (value_eqb _ _) eqn:E; symmetry.
  1:{ apply value_eqb_eq, key_of_pairs_inj in E; [ | rewrite map_fst_pairs; exact H_nd | rewrite !map_fst_pairs; reflexivity ].
      apply (map_pairs_eq_iff _ (fun a => a)) in E. exact E. }
  1:{ apply Bool.not_true_iff_false. intros H. apply (map_pairs_eq_iff _ (fun a => a)) in H.
      apply value_eqb_neq in E. apply E. rewrite H. reflexivity. }
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_key_at : forall (store env : locals) x ks v,
      map.get env x = Some v -> interp_expr store env (key_at ks (EVar x)) = row_key_on ks v.
  Proof.
    intros * H. destruct ks as [ | a [ | b ks ] ].
    1: reflexivity.
    1: cbn [key_at interp_expr]; unfold get_local; rewrite H; reflexivity.
    cbn [key_at interp_expr]. unfold row_key_on. rewrite map_map.
    change (key_of_pairs (List.map ?f (a :: b :: ks))) with (VRecord (record_sort (List.map f (a :: b :: ks)))).
    do 2 f_equal. apply map_ext. intros c. cbn [interp_expr]. unfold get_local. rewrite H. reflexivity.
  Qed.

  Lemma interp_key_val : forall (store env : locals) ps,
      interp_expr store env (key_val ps) = key_of_pairs (List.map (fun p => (fst p, interp_expr store env (snd p))) ps).
  Proof.
    intros. destruct ps as [ | [ a k ] [ | p2 ps ] ]; [ reflexivity | reflexivity | ].
    cbn [key_val interp_expr key_of_pairs List.map]. do 2 f_equal.
    destruct p2. cbn [fst snd]. do 2 f_equal. apply map_ext. intros [ ? ? ]. reflexivity.
  Qed.

  Lemma interp_key_eq : forall (store env : locals) x ks k v,
      free_immut_in x k = false ->
      interp_expr store (map.put env x v) (EBinop OEq (key_at ks (EVar x)) k)
      = VBool (value_eqb (row_key_on ks v) (interp_expr store env k)).
  Proof.
    intros * H. cbn [interp_expr interp_binop]. rewrite (interp_key_at _ _ _ _ v) by apply map.get_put_same.
    rewrite <- (not_free_immut_put_sem k x store env v H). reflexivity.
  Qed.

  Lemma key_ok_single : forall rt a kt,
      access_record rt a = Success kt -> key_ok rt [a] /\ kt = key_ty rt [a].
  Proof.
    intros * H. split.
    1:{ split; [ discriminate | split; [ repeat constructor; intros [] | ] ].
        constructor; [ | constructor ]. apply access_record_sound in H. apply in_map with (f := fst) in H. exact H. }
    1: cbn [key_ty]; unfold get_attr_type; rewrite H; reflexivity.
  Qed.

  Lemma key_ok_access : forall rt ks a,
      key_ok rt ks -> In a ks -> access_record rt a = Success (get_attr_type rt a).
  Proof.
    intros * (_ & _ & H) H_a. rewrite Forall_forall in H.
    destruct (In_access_record _ _ _ (H a H_a)) as [ t E ]. unfold get_attr_type. rewrite E. reflexivity.
  Qed.

  Lemma access_fields_ty : forall (Gstore Genv : tenv) x rt ks,
      map.get Genv x = Some (TRecord rt) ->
      (forall c, In c ks -> access_record rt c = Success (get_attr_type rt c)) ->
      Forall2 (type_of Gstore Genv) (List.map (fun c => EAccess (EVar x) c) ks) (List.map (get_attr_type rt) ks).
  Proof.
    induction ks as [ | c ks IH ]; intros H_x H; cbn [List.map]; constructor.
    1: econstructor; [ constructor; exact H_x | apply H; left; reflexivity ].
    1: apply IH; [ exact H_x | intros; apply H; right; assumption ].
  Qed.

  Lemma key_at_ty : forall (Gstore Genv : tenv) x rt ks,
      map.get Genv x = Some (TRecord rt) -> key_ok rt ks ->
      type_of Gstore Genv (key_at ks (EVar x)) (key_ty rt ks).
  Proof.
    intros * H_x H_k.
    pose proof (fun a => key_ok_access _ _ a H_k) as H_acc. destruct H_k as (H_ne & H_nd & _).
    destruct ks as [ | a [ | b ks ] ]; [ contradiction | | ].
    1: cbn [key_at key_ty]; econstructor; [ constructor; exact H_x | apply H_acc; left; reflexivity ].
    cbn [key_at key_ty].
    apply TyERecord with (tl := List.map (fun c => (c, get_attr_type rt c)) (a :: b :: ks)).
    1: rewrite !map_fst_pairs; reflexivity.
    2: apply Permuted_record_sort.
    2: rewrite map_fst_pairs; exact H_nd.
    2: apply StronglySorted_record_sort.
    rewrite !map_map. apply access_fields_ty; assumption.
  Qed.

  Lemma key_ty_wf : forall rt ks, type_wf (TRecord rt) -> key_ok rt ks -> type_wf (key_ty rt ks).
  Proof.
    intros * H_wf (H_ne & H_nd & _).
    destruct ks as [ | a [ | b ks ] ]; [ contradiction | apply get_attr_type_ty_wf; exact H_wf | ].
    cbn [key_ty]. set (tl := List.map (fun c => (c, get_attr_type rt c)) (a :: b :: ks)).
    constructor.
    1:{ apply Permutation_NoDup with (l := List.map fst tl); [ apply Permutation_map, Permuted_record_sort | ].
        unfold tl. rewrite map_fst_pairs. exact H_nd. }
    1: apply StronglySorted_record_sort.
    1:{ apply Forall_forall. intros t H_t.
        apply Permutation_in with (l' := List.map snd tl) in H_t;
          [ | apply Permutation_map, Permutation_sym, Permuted_record_sort ].
        unfold tl in H_t. rewrite map_map in H_t. apply in_map_iff in H_t as (c & <- & _).
        apply get_attr_type_ty_wf; exact H_wf. }
  Qed.

  Lemma access_fields_ty_inv : forall (Gstore Genv : tenv) x rt ks ts,
      map.get Genv x = Some (TRecord rt) ->
      Forall2 (type_of Gstore Genv) (List.map (fun c => EAccess (EVar x) c) ks) ts ->
      ts = List.map (get_attr_type rt) ks /\ Forall (fun a => In a (List.map fst rt)) ks.
  Proof.
    induction ks as [ | c ks IH ]; intros ts H_x H; cbn [List.map] in *; inversion H; subst; [ auto | ].
    lazymatch goal with H : type_of _ _ (EAccess _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get _ _ = Some (TRecord _) |- _ => rewrite H_x in H; injection H as <- end.
    lazymatch goal with H : Forall2 _ _ _ |- _ => apply IH in H as [ -> ? ]; [ | exact H_x ] end.
    lazymatch goal with H : access_record _ _ = Success _ |- _ => rename H into E end.
    split.
    1: f_equal; unfold get_attr_type; rewrite E; reflexivity.
    1: constructor; [ apply access_record_sound in E; apply in_map with (f := fst) in E; exact E | assumption ].
  Qed.

  Lemma key_at_ty_inv : forall (Gstore Genv : tenv) x rt ks kt,
      map.get Genv x = Some (TRecord rt) -> NoDup ks -> ks <> nil ->
      type_of Gstore Genv (key_at ks (EVar x)) kt -> key_ok rt ks /\ kt = key_ty rt ks.
  Proof.
    intros * H_x H_nd H_ne H.
    destruct ks as [ | a [ | b ks ] ]; [ contradiction | | ].
    1:{ cbn [key_at] in H. inversion H; subst.
        lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : map.get _ _ = Some (TRecord _) |- _ => rewrite H_x in H; injection H as <- end.
        apply key_ok_single; assumption. }
    cbn [key_at] in H. inversion H; subst.
    lazymatch goal with
    | E : List.map fst _ = List.map fst ?tl, F : Forall2 _ _ _, P : Permutation ?tl _, S : StronglySorted _ _ |- _ =>
        rename E into E_n, F into H_f, P into H_p, S into H_s; set (tl0 := tl) in *; clearbody tl0
    end.
    change ((a, EAccess (EVar x) a) :: (b, EAccess (EVar x) b) :: List.map (fun c => (c, EAccess (EVar x) c)) ks)
      with (List.map (fun c => (c, EAccess (EVar x) c)) (a :: b :: ks)) in E_n, H_f.
    rewrite map_fst_pairs in E_n. rewrite map_map in H_f.
    apply access_fields_ty_inv with (rt := rt) in H_f as [ E_s H_in ]; [ | exact H_x ].
    assert (E_tl : tl0 = List.map (fun c => (c, get_attr_type rt c)) (a :: b :: ks)).
    1: apply pairs_of_fst_snd; [ symmetry; exact E_n | exact E_s ].
    split; [ split; [ discriminate | split; assumption ] | ].
    cbn [key_ty]. f_equal. subst tl0.
    set (tlk := List.map (fun c => (c, get_attr_type rt c)) (a :: b :: ks)) in *.
    assert (H_ndk : NoDup (List.map fst tlk)) by (unfold tlk; rewrite map_fst_pairs; exact H_nd).
    apply Forall2_eq. apply (TypeSound.Forall2_Permuted_StronglySorted _ _ eq tlk tlk tl' (record_sort tlk)).
    1: clear; induction tlk; constructor; auto.
    1: exact H_ndk.
    1: intros; subst; reflexivity.
    1: exact H_p.
    1: apply Permuted_record_sort.
    1: exact H_s.
    1: apply StronglySorted_record_sort.
  Qed.
  Lemma interp_key_at_local : forall (store env : locals) x ks,
      interp_expr store env (key_at ks (EVar x)) = row_key_on ks (get_local env x).
  Proof.
    intros. destruct ks as [ | a [ | b ks ] ]; [ reflexivity | reflexivity | ].
    cbn [key_at interp_expr]. unfold row_key_on. rewrite map_map.
    change (key_of_pairs (List.map ?f (a :: b :: ks))) with (VRecord (record_sort (List.map f (a :: b :: ks)))).
    reflexivity.
  Qed.

  Lemma interp_key_conj : forall (store env : locals) x ps,
      ps <> nil ->
      interp_expr store env (key_conj x ps)
      = VBool (forallb (fun p => value_eqb (row_key (fst p) (get_local env x)) (interp_expr store env (snd p))) ps).
  Proof.
    induction ps as [ | [ a k ] ps IH ]; intros H; [ contradiction | ].
    destruct ps as [ | p ps ]; cbn [forallb fst snd].
    1: cbn [key_conj interp_expr interp_binop]; rewrite Bool.andb_true_r; reflexivity.
    rewrite key_conj_cons by discriminate. cbn [interp_expr]. rewrite IH by discriminate. reflexivity.
  Qed.
  Lemma key_at_var_record : forall (Gstore Genv : tenv) x ks t,
      ks <> nil -> type_of Gstore Genv (key_at ks (EVar x)) t -> exists rt, map.get Genv x = Some (TRecord rt).
  Proof.
    intros * H_ne H. destruct ks as [ | a [ | b ks ] ]; [ contradiction | | ]; cbn [key_at] in H; inversion H; subst.
    1:{ lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; eauto end. }
    lazymatch goal with H : Forall2 _ _ _ |- _ => cbn [List.map snd] in H; inversion H; subst end.
    lazymatch goal with H : type_of _ _ (EAccess _ a) _ |- _ => inversion H; subst end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; eauto end.
  Qed.

  Lemma key_eq_ty_inv : forall (Gstore Genv : tenv) x ks k tr,
      NoDup ks -> ks <> nil -> free_immut_in x k = false ->
      type_of Gstore (map.put Genv x tr) (EBinop OEq (key_at ks (EVar x)) k) TBool ->
      exists rt, tr = TRecord rt /\ key_ok rt ks /\ type_of Gstore Genv k (key_ty rt ks).
  Proof.
    intros * H_nd H_ne H_free H. inversion H; subst.
    lazymatch goal with H : type_of_binop OEq _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H1 : type_of _ _ (key_at _ _) _, H2 : type_of _ _ k _ |- _ => rename H1 into H_kx; rename H2 into H_k end.
    destruct (key_at_var_record _ _ _ _ _ H_ne H_kx) as [ rt E ]. rewrite map.get_put_same in E. injection E as ->.
    destruct (key_at_ty_inv _ _ _ _ _ _ (map.get_put_same _ _ _) H_nd H_ne H_kx) as [ H_ok -> ].
    exists rt. split; [ reflexivity | split; [ exact H_ok | ] ]. eapply not_free_immut_put_ty; eassumption.
  Qed.
End WithMap.
