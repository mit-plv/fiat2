Require Import fiat2.Language fiat2.Value fiat2.Interpret fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.TransfSound
  fiat2.index.Cleanup.
Require Import coqutil.Map.Interface.
From Stdlib Require Import String List Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* Two cleanups: a lookup in a stored dictionary, or an update of one, made more than once in an expression is made
   once, bound by a let. An unverified search picks what to share; the replacement is proved sound in general. *)

(* Whether a binder of y stops s from being replaced by x below it *)
Definition rebinds (s : expr) (x y : string) : bool := String.eqb y x || free_immut_in y s.

(* e with s replaced by x, except below a binder of x or of a variable free in s *)
Fixpoint share (s : expr) (x : string) (e : expr) : expr :=
  if expr_eqb e s then EVar x
  else
    match e with
    | EVar _ | ELoc _ | EAtom _ => e
    | EUnop o e1 => EUnop o (share s x e1)
    | EBinop o e1 e2 => EBinop o (share s x e1) (share s x e2)
    | ETernop o e1 e2 e3 => ETernop o (share s x e1) (share s x e2) (share s x e3)
    | EIf e1 e2 e3 => EIf (share s x e1) (share s x e2) (share s x e3)
    | ELet e1 y e2 => ELet (share s x e1) y (if rebinds s x y then e2 else share s x e2)
    | EFlatmap tag e1 y e2 => EFlatmap tag (share s x e1) y (if rebinds s x y then e2 else share s x e2)
    | EFold e1 e2 y z e3 =>
        EFold (share s x e1) (share s x e2) y z (if rebinds s x y || rebinds s x z then e3 else share s x e3)
    | EACFold ag e1 => EACFold ag (share s x e1)
    | EACIFold ag e1 => EACIFold ag (share s x e1)
    | ERecord l => ERecord (List.map (fun '(f, e1) => (f, share s x e1)) l)
    | EAccess e1 f => EAccess (share s x e1) f
    | EOptMatch e1 e2 y e3 => EOptMatch (share s x e1) (share s x e2) y (if rebinds s x y then e3 else share s x e3)
    | ESort tag e1 => ESort tag (share s x e1)
    end.

(* How many times share replaces s *)
Fixpoint shared (s : expr) (x : string) (e : expr) : nat :=
  if expr_eqb e s then 1
  else
    match e with
    | EVar _ | ELoc _ | EAtom _ => 0
    | EUnop _ e1 | EACFold _ e1 | EACIFold _ e1 | EAccess e1 _ | ESort _ e1 => shared s x e1
    | EBinop _ e1 e2 => shared s x e1 + shared s x e2
    | ETernop _ e1 e2 e3 | EIf e1 e2 e3 => shared s x e1 + shared s x e2 + shared s x e3
    | ELet e1 y e2 | EFlatmap _ e1 y e2 => shared s x e1 + if rebinds s x y then 0 else shared s x e2
    | EFold e1 e2 y z e3 => shared s x e1 + shared s x e2 + if rebinds s x y || rebinds s x z then 0 else shared s x e3
    | ERecord l => fold_right (fun '(_, e1) n => shared s x e1 + n) 0 l
    | EOptMatch e1 e2 y e3 => shared s x e1 + shared s x e2 + if rebinds s x y then 0 else shared s x e3
    end.

(* Whether e always evaluates s, outside any branch or loop body, so that binding it first costs nothing *)
Fixpoint evaluates (s : expr) (x : string) (e : expr) : bool :=
  expr_eqb e s ||
    match e with
    | EVar _ | ELoc _ | EAtom _ => false
    | EUnop _ e1 | EACFold _ e1 | EACIFold _ e1 | EAccess e1 _ | ESort _ e1 | EIf e1 _ _ | EOptMatch e1 _ _ _
    | EFlatmap _ e1 _ _ => evaluates s x e1
    | EBinop _ e1 e2 | EFold e1 e2 _ _ _ => evaluates s x e1 || evaluates s x e2
    | ETernop _ e1 e2 e3 => evaluates s x e1 || evaluates s x e2 || evaluates s x e3
    | ELet e1 y e2 => evaluates s x e1 || (negb (rebinds s x y) && evaluates s x e2)
    | ERecord l => existsb (fun '(_, e1) => evaluates s x e1) l
    end.

(* Every variable named in e, free or bound *)
Fixpoint names_in (e : expr) : list string :=
  match e with
  | EVar y => [y]
  | ELoc _ | EAtom _ => []
  | EUnop _ e1 | EACFold _ e1 | EACIFold _ e1 | EAccess e1 _ | ESort _ e1 => names_in e1
  | EBinop _ e1 e2 => names_in e1 ++ names_in e2
  | ETernop _ e1 e2 e3 | EIf e1 e2 e3 => names_in e1 ++ names_in e2 ++ names_in e3
  | ELet e1 y e2 | EFlatmap _ e1 y e2 => y :: names_in e1 ++ names_in e2
  | EFold e1 e2 y z e3 => y :: z :: names_in e1 ++ names_in e2 ++ names_in e3
  | ERecord l => List.concat (List.map (fun '(_, e1) => names_in e1) l)
  | EOptMatch e1 e2 y e3 => y :: names_in e1 ++ names_in e2 ++ names_in e3
  end.

(* The subterms of e satisfying p, each before its own subterms *)
Fixpoint subterms_where (p : expr -> bool) (e : expr) : list expr :=
  (if p e then [e] else []) ++
    match e with
    | EVar _ | ELoc _ | EAtom _ => []
    | EUnop _ e1 | EACFold _ e1 | EACIFold _ e1 | EAccess e1 _ | ESort _ e1 => subterms_where p e1
    | EBinop _ e1 e2 => subterms_where p e1 ++ subterms_where p e2
    | ETernop _ e1 e2 e3 | EIf e1 e2 e3 => subterms_where p e1 ++ subterms_where p e2 ++ subterms_where p e3
    | ELet e1 _ e2 | EFlatmap _ e1 _ e2 => subterms_where p e1 ++ subterms_where p e2
    | EFold e1 e2 _ _ e3 | EOptMatch e1 e2 _ e3 => subterms_where p e1 ++ subterms_where p e2 ++ subterms_where p e3
    | ERecord l => List.concat (List.map (fun '(_, e1) => subterms_where p e1) l)
    end.

(* A lookup in a stored dictionary *)
Definition stored_lookup (s : expr) : bool :=
  match s with EBinop OLookup d _ => is_store_path d | _ => false end.

(* A stored dictionary, restricted to a range or left as it is in one case of a match *)
Fixpoint from_stored (e : expr) : bool :=
  match e with
  | ETernop ODictRange d _ _ | EOptMatch _ d _ _ => from_stored d
  | _ => is_store_path e
  end.

Definition stored_update (s : expr) : bool := from_stored s && negb (is_store_path s).

(* A name not in l, from x by primes *)
Fixpoint fresh_from (fuel : nat) (x : string) (l : list string) : string :=
  match fuel with
  | O => x
  | S fuel => if existsb (String.eqb x) l then fresh_from fuel (x ++ "'") l else x
  end.

(* A subterm s of e satisfying p, made at least twice, once where e always makes it, is made once first *)
Definition share_one (p : expr -> bool) (name : string) (e s : expr) : expr :=
  let x := fresh_from (List.length (names_in e)) name (names_in e) in
  if p s && negb (free_immut_in x e) && Nat.leb 2 (shared s x e) && evaluates s x e
  then ELet s x (share s x e) else e.

Definition share_head (p : expr -> bool) (name : string) (e : expr) : expr :=
  fold_left (share_one p name) (subterms_where p e) e.

Definition share_lookups_head : expr -> expr := share_head stored_lookup "_found".

Definition share_updates_head : expr -> expr := share_head stored_update "_updated".

(* The record of a table's new indexes, with the lookup s made once as x, as the rule leaves a write *)
Definition shared_idxs (s : expr) (x : string) (fs : list (string * expr)) : expr :=
  ERecord [("idx", ELet s x (ERecord (List.map (fun '(f, e) => (f, share s x e)) fs)))].

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Ltac put_swap :=
    repeat lazymatch goal with
      | H : (?a =? ?b) = false |- _ => apply String.eqb_neq in H
      | H : (?a =? ?b) = true |- _ => apply String.eqb_eq in H; subst
      end.

  Lemma rebinds_false : forall s x y, rebinds s x y = false -> y <> x /\ free_immut_in y s = false.
  Proof.
    unfold rebinds; intros * H. apply Bool.orb_false_iff in H as [ H1 H2 ].
    split; [ apply String.eqb_neq; exact H1 | exact H2 ].
  Qed.

  (* Below a binder of y, which share enters unless y rebinds *)
  Lemma share_under_sem : forall s x y e (store env : locals) vs v,
      (forall env vs, free_immut_in x e = false -> interp_expr store env s = vs ->
                      interp_expr store (map.put env x vs) (share s x e) = interp_expr store env e) ->
      negb (String.eqb x y) && free_immut_in x e = false -> interp_expr store env s = vs ->
      interp_expr store (map.put (map.put env x vs) y v) (if rebinds s x y then e else share s x e)
      = interp_expr store (map.put env y v) e.
  Proof.
    intros * IH H_x H_s. destruct (rebinds s x y) eqn:E_r.
    1:{ destruct (String.eqb x y) eqn:E_xy.
        1: apply String.eqb_eq in E_xy; subst; rewrite Properties.map.put_put_same; reflexivity.
        apply String.eqb_neq in E_xy. rewrite Properties.map.put_put_diff by congruence.
        symmetry; apply not_free_immut_put_sem. exact H_x. }
    apply rebinds_false in E_r as [ H_yx H_ys ].
    assert (E_xy : String.eqb x y = false) by (apply String.eqb_neq; congruence).
    rewrite E_xy in H_x. rewrite Properties.map.put_put_diff by congruence.
    apply IH; [ exact H_x | ]. rewrite <- not_free_immut_put_sem by exact H_ys. exact H_s.
  Qed.

  (* Below binders of y and z *)
  Lemma share_under2_sem : forall s x y z e (store env : locals) vs v a,
      (forall env vs, free_immut_in x e = false -> interp_expr store env s = vs ->
                      interp_expr store (map.put env x vs) (share s x e) = interp_expr store env e) ->
      negb (String.eqb x y) && negb (String.eqb x z) && free_immut_in x e = false -> interp_expr store env s = vs ->
      interp_expr store (map.put (map.put (map.put env x vs) y v) z a)
        (if rebinds s x y || rebinds s x z then e else share s x e)
      = interp_expr store (map.put (map.put env y v) z a) e.
  Proof.
    intros * IH H_x H_s. destruct (String.eqb x z) eqn:E_xz.
    1:{ apply String.eqb_eq in E_xz; subst. unfold rebinds. rewrite (String.eqb_refl z), Bool.orb_true_r.
        destruct (String.eqb y z) eqn:E_yz.
        1: apply String.eqb_eq in E_yz; subst; rewrite !Properties.map.put_put_same; reflexivity.
        apply String.eqb_neq in E_yz. rewrite (Properties.map.put_put_diff _ z y) by congruence.
        rewrite Properties.map.put_put_same. reflexivity. }
    destruct (String.eqb x y) eqn:E_xy.
    1:{ apply String.eqb_eq in E_xy; subst. unfold rebinds. rewrite (String.eqb_refl y).
        rewrite Properties.map.put_put_same. reflexivity. }
    cbn [negb andb] in H_x. apply String.eqb_neq in E_xy, E_xz.
    rewrite (Properties.map.put_put_diff _ x y), (Properties.map.put_put_diff _ x z) by congruence.
    destruct (rebinds s x y || rebinds s x z) eqn:E_r.
    1: symmetry; apply not_free_immut_put_sem; exact H_x.
    apply Bool.orb_false_iff in E_r as [ E_y E_z ].
    apply rebinds_false in E_y as [ _ H_y ], E_z as [ _ H_z ].
    apply IH; [ exact H_x | ]. rewrite <- !not_free_immut_put_sem by assumption. exact H_s.
  Qed.

  Lemma share_sem : forall s x e (store env : locals) vs,
      free_immut_in x e = false -> interp_expr store env s = vs ->
      interp_expr store (map.put env x vs) (share s x e) = interp_expr store env e.
  Proof.
    intros s x e. induction e using expr_IH; intros store env vs H_x H_s;
      cbn [share]; destruct (expr_eqb _ s) eqn:E_s;
      try (apply expr_eqb_true in E_s; rewrite <- E_s in H_s; cbn [interp_expr]; unfold get_local;
           rewrite map.get_put_same; symmetry; exact H_s);
      cbn [free_immut_in] in H_x; repeat rewrite Bool.orb_false_iff in H_x.
    all: cbn [interp_expr].
    - unfold get_local. rewrite map.get_put_diff; [ reflexivity | intro E; subst; rewrite String.eqb_refl in H_x; discriminate ].
    - reflexivity.
    - reflexivity.
    - rewrite IHe by assumption. reflexivity.
    - rewrite IHe1, IHe2 by intuition. reflexivity.
    - rewrite IHe1, IHe2, IHe3 by intuition. reflexivity.
    - rewrite IHe1, IHe2, IHe3 by intuition. reflexivity.
    - rewrite IHe1 by intuition. apply share_under_sem; [ exact (IHe2 store) | intuition | exact H_s ].
    - rewrite IHe1 by intuition. destruct H_x as [ H_x1 H_x2 ].
      destruct tag; destruct (interp_expr store env e1); try reflexivity.
      all: first [ f_equal; apply flat_map_ext | do 2 f_equal; apply flat_map_ext ]; intros;
        erewrite share_under_sem; [ reflexivity | exact (IHe2 store) | exact H_x2 | exact H_s ].
    - rewrite IHe by assumption. reflexivity.
    - rewrite IHe by assumption. reflexivity.
    - rewrite IHe1 by intuition. destruct (interp_expr store env e1); try reflexivity.
      rewrite IHe2 by intuition.
      apply In_fold_right_ext with (P := fun _ => True); auto. intros. split; auto.
      apply share_under2_sem; [ exact (IHe3 store) | intuition | exact H_s ].
    - clear E_s. do 2 f_equal. induction l as [ | [ f e ] l IHl ]; [ reflexivity | ].
      cbn [List.map existsb] in *. rewrite Bool.orb_false_iff in H_x. inversion H as [ | ? ? H_e H_l ]; subst.
      cbn [snd] in H_e. f_equal; [ f_equal; apply H_e; intuition | apply IHl; intuition ].
    - rewrite IHe by assumption. reflexivity.
    - rewrite IHe1, IHe2 by intuition.
      destruct (interp_expr store env e1) as [ | | | [ v | ] | | | | | | ]; try reflexivity.
      apply share_under_sem; [ exact (IHe3 store) | intuition | exact H_s ].
    - rewrite IHe by assumption. reflexivity.
  Qed.
  Lemma share_under_ty : forall s x ts y e (Gstore Genv : tenv) ty t,
      (forall Genv t, free_immut_in x e = false -> type_of Gstore Genv e t ->
                      type_of Gstore (map.put Genv x ts) (share s x e) t) ->
      negb (String.eqb x y) && free_immut_in x e = false -> type_of Gstore (map.put Genv y ty) e t ->
      type_of Gstore (map.put (map.put Genv x ts) y ty) (if rebinds s x y then e else share s x e) t.
  Proof.
    intros * IH H_x H_e. destruct (String.eqb x y) eqn:E_xy.
    1:{ apply String.eqb_eq in E_xy; subst. unfold rebinds. rewrite String.eqb_refl.
        rewrite Properties.map.put_put_same. exact H_e. }
    cbn [negb andb] in H_x. apply String.eqb_neq in E_xy.
    rewrite Properties.map.put_put_diff by congruence.
    destruct (rebinds s x y); [ apply not_free_immut_put_ty2; assumption | apply IH; assumption ].
  Qed.

  Lemma share_under2_ty : forall s x ts y z e (Gstore Genv : tenv) ty tz t,
      (forall Genv t, free_immut_in x e = false -> type_of Gstore Genv e t ->
                      type_of Gstore (map.put Genv x ts) (share s x e) t) ->
      negb (String.eqb x y) && negb (String.eqb x z) && free_immut_in x e = false ->
      type_of Gstore (map.put (map.put Genv y ty) z tz) e t ->
      type_of Gstore (map.put (map.put (map.put Genv x ts) y ty) z tz)
        (if rebinds s x y || rebinds s x z then e else share s x e) t.
  Proof.
    intros * IH H_x H_e. destruct (String.eqb x z) eqn:E_xz.
    1:{ apply String.eqb_eq in E_xz; subst. unfold rebinds. rewrite (String.eqb_refl z), Bool.orb_true_r.
        destruct (String.eqb y z) eqn:E_yz.
        1: apply String.eqb_eq in E_yz; subst; rewrite !Properties.map.put_put_same in *; exact H_e.
        apply String.eqb_neq in E_yz. rewrite (Properties.map.put_put_diff _ z y) by congruence.
        rewrite Properties.map.put_put_same. exact H_e. }
    destruct (String.eqb x y) eqn:E_xy.
    1:{ apply String.eqb_eq in E_xy; subst. unfold rebinds. rewrite (String.eqb_refl y).
        rewrite Properties.map.put_put_same. exact H_e. }
    cbn [negb andb] in H_x. apply String.eqb_neq in E_xy, E_xz.
    rewrite (Properties.map.put_put_diff _ x y), (Properties.map.put_put_diff _ x z) by congruence.
    destruct (rebinds s x y || rebinds s x z); [ apply not_free_immut_put_ty2; assumption | apply IH; assumption ].
  Qed.

  Lemma share_record_ty : forall s x ts (l : list (string * expr)) (Gstore Genv : tenv) (tl : list (string * type)),
      Forall (fun p : string * expr => forall Genv t, free_immut_in x (snd p) = false -> type_of Gstore Genv (snd p) t ->
                                      type_of Gstore (map.put Genv x ts) (share s x (snd p)) t) l ->
      existsb (fun '(_, e) => free_immut_in x e) l = false ->
      Forall2 (type_of Gstore Genv) (List.map snd l) (List.map snd tl) ->
      Forall2 (type_of Gstore (map.put Genv x ts)) (List.map snd (List.map (fun '(f, e) => (f, share s x e)) l))
        (List.map snd tl).
  Proof.
    induction l as [ | [ f e ] l IHl ]; intros * H H_x H_f; destruct tl as [ | t1 tl ]; inversion H_f; subst;
      cbn [List.map snd] in *; [ constructor | ].
    cbn [existsb] in H_x. apply Bool.orb_false_iff in H_x as [ H_x1 H_x2 ].
    inversion H as [ | ? ? H_e H_l ]; subst.
    constructor; [ apply H_e; assumption | apply IHl; assumption ].
  Qed.

  Lemma share_ty : forall s x ts e (Gstore : tenv),
      (forall G t', type_of Gstore G s t' -> t' = ts) ->
      forall Genv t, free_immut_in x e = false -> type_of Gstore Genv e t ->
      type_of Gstore (map.put Genv x ts) (share s x e) t.
  Proof.
    intros s x ts e Gstore H_u. induction e using expr_IH; intros Genv t H_x H_e;
      cbn [share]; destruct (expr_eqb _ s) eqn:E_s;
      try (apply expr_eqb_true in E_s; rewrite <- E_s in H_u; rewrite (H_u _ _ H_e); constructor;
           apply map.get_put_same);
      cbn [free_immut_in] in H_x; repeat rewrite Bool.orb_false_iff in H_x;
      repeat lazymatch goal with H : _ /\ _ |- _ => destruct H end.
    - inversion H_e; subst. constructor.
      rewrite map.get_put_diff; [ assumption | intro E; subst; rewrite String.eqb_refl in H_x; discriminate ].
    - inversion H_e; subst. constructor. assumption.
    - inversion H_e; subst. constructor. assumption.
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; [ eauto | ].
      apply share_under_ty; [ intros; apply IHe2; assumption | assumption | assumption ].
    - inversion H_e; subst; econstructor; eauto.
      all: apply share_under_ty; [ intros; apply IHe2; assumption | assumption | assumption ].
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; [ eauto | eauto | ].
      apply share_under2_ty; [ intros; apply IHe3; assumption | assumption | assumption ].
    - inversion H_e; subst. apply TyERecord with (tl := tl); [ | | assumption | assumption | assumption ].
      1: rewrite List.map_map; erewrite List.map_ext; [ eassumption | intros [ ? ? ]; reflexivity ].
      eapply share_record_ty; eassumption.
    - inversion H_e; subst. econstructor; eauto.
    - inversion H_e; subst. econstructor; [ eauto | eauto | ].
      apply share_under_ty; [ intros; apply IHe3; assumption | assumption | assumption ].
    - inversion H_e; subst; econstructor; eauto.
  Qed.
  Lemma pos_add : forall a b, 0 < a + b -> 0 < a \/ 0 < b.
  Proof. intros; lia. Qed.

  (* Below a binder of y that does not rebind, s typed there is typed above it *)
  Lemma rebinds_typed : forall s x y (Gstore Genv : tenv) ty,
      rebinds s x y = false -> (exists ts, type_of Gstore (map.put Genv y ty) s ts) ->
      exists ts, type_of Gstore Genv s ts.
  Proof.
    intros * E_r [ ts H ]. apply rebinds_false in E_r as [ _ H_y ].
    exists ts. eapply not_free_immut_put_ty; eassumption.
  Qed.

  Lemma shared_record_typed : forall s x (l : list (string * expr)) (Gstore Genv : tenv) (tl : list (string * type)),
      Forall (fun p : string * expr => forall Genv t, type_of Gstore Genv (snd p) t -> 0 < shared s x (snd p) ->
                                                      exists ts, type_of Gstore Genv s ts) l ->
      Forall2 (type_of Gstore Genv) (List.map snd l) (List.map snd tl) ->
      0 < fold_right (fun '(_, e1) n => shared s x e1 + n) 0 l ->
      exists ts, type_of Gstore Genv s ts.
  Proof.
    induction l as [ | [ f e ] l IHl ]; intros * H H_f H_n; cbn [fold_right] in H_n; [ lia | ].
    destruct tl as [ | t1 tl ]; inversion H_f; subst. inversion H as [ | ? ? H_e H_l ]; subst.
    destruct (shared s x e) eqn:E0;
      [ eapply IHl; [ eassumption | eassumption | lia ] | eapply H_e; [ eassumption | cbn [snd]; rewrite E0; lia ] ].
  Qed.

  (* A term s that share replaces is typed where it is bound *)
  Lemma shared_typed : forall s x e (Gstore Genv : tenv) t,
      type_of Gstore Genv e t -> 0 < shared s x e -> exists ts, type_of Gstore Genv s ts.
  Proof.
    intros s x e Gstore. induction e using expr_IH; intros Genv t H_e H_n;
      cbn [shared] in H_n; destruct (expr_eqb _ s) eqn:E_s;
      try (apply expr_eqb_true in E_s; rewrite <- E_s; exists t; exact H_e); try lia.
    all: inversion H_e; subst.
    - eapply IHe; eassumption.
    - apply pos_add in H_n as [ H_n | H_n ]; [ eapply IHe1 | eapply IHe2 ]; eassumption.
    - apply pos_add in H_n as [ H_n | H_n ]; [ apply pos_add in H_n as [ H_n | H_n ] | ];
        [ eapply IHe1 | eapply IHe2 | eapply IHe3 ]; eassumption.
    - apply pos_add in H_n as [ H_n | H_n ]; [ apply pos_add in H_n as [ H_n | H_n ] | ];
        [ eapply IHe1 | eapply IHe2 | eapply IHe3 ]; eassumption.
    - apply pos_add in H_n as [ H_n | H_n ]; [ eapply IHe1; eassumption | ].
      destruct (rebinds s x x0) eqn:E_r; [ lia | ].
      eapply rebinds_typed; [ exact E_r | eapply IHe2; eassumption ].
    - apply pos_add in H_n as [ H_n | H_n ]; [ eapply IHe1; eassumption | ].
      destruct (rebinds s x x0) eqn:E_r; [ lia | ].
      eapply rebinds_typed; [ exact E_r | eapply IHe2; eassumption ].
    - apply pos_add in H_n as [ H_n | H_n ]; [ eapply IHe1; eassumption | ].
      destruct (rebinds s x x0) eqn:E_r; [ lia | ].
      eapply rebinds_typed; [ exact E_r | eapply IHe2; eassumption ].
    - apply pos_add in H_n as [ H_n | H_n ]; [ eapply IHe1; eassumption | ].
      destruct (rebinds s x x0) eqn:E_r; [ lia | ].
      eapply rebinds_typed; [ exact E_r | eapply IHe2; eassumption ].
    - eapply IHe; eassumption.
    - eapply IHe; eassumption.
    - apply pos_add in H_n as [ H_n | H_n ]; [ apply pos_add in H_n as [ H_n | H_n ] | ];
        [ eapply IHe1; eassumption | eapply IHe2; eassumption | ].
      destruct (rebinds s x x0 || rebinds s x y) eqn:E_r; [ lia | ].
      apply Bool.orb_false_iff in E_r as [ E_1 E_2 ].
      eapply rebinds_typed with (y := x0); [ exact E_1 | ].
      eapply rebinds_typed with (y := y); [ exact E_2 | ].
      eapply IHe3; eassumption.
    - eapply shared_record_typed; eassumption.
    - eapply IHe; eassumption.
    - apply pos_add in H_n as [ H_n | H_n ]; [ apply pos_add in H_n as [ H_n | H_n ] | ];
        [ eapply IHe1; eassumption | eapply IHe2; eassumption | ].
      destruct (rebinds s x x0) eqn:E_r; [ lia | ].
      eapply rebinds_typed; [ exact E_r | eapply IHe3; eassumption ].
    - eapply IHe; eassumption.
    - eapply IHe; eassumption.
    - eapply IHe; eassumption.
  Qed.
  Lemma stored_lookup_ty_unique : forall s (Gstore G1 G2 : tenv) t1 t2,
      stored_lookup s = true -> type_of Gstore G1 s t1 -> type_of Gstore G2 s t2 -> t1 = t2.
  Proof.
    intros * H H1 H2. destruct s as [ | | | | o d k | | | | | | | | | | | ]; try discriminate.
    destruct o; try discriminate. cbn [stored_lookup] in H.
    inversion H1; inversion H2; subst.
    repeat lazymatch goal with H : type_of_binop OLookup _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with
    | H1 : type_of _ G1 d _, H2 : type_of _ G2 d _ |- _ => pose proof (store_path_ty_unique _ _ _ _ _ _ H H1 H2) as E
    end.
    injection E as <- <- <-. reflexivity.
  Qed.

  Lemma from_stored_ty_unique : forall s (Gstore G1 G2 : tenv) t1 t2,
      from_stored s = true -> type_of Gstore G1 s t1 -> type_of Gstore G2 s t2 -> t1 = t2.
  Proof.
    induction s; intros * H H1 H2; cbn [from_stored] in H; try discriminate;
      try (eapply store_path_ty_unique; eassumption).
    1:{ destruct o; try discriminate. inversion H1; inversion H2; subst.
        repeat lazymatch goal with H : type_of_ternop ODictRange _ _ _ _ |- _ => inversion H; subst; clear H end.
        eapply IHs1; eassumption. }
    inversion H1; inversion H2; subst. eapply IHs2; eassumption.
  Qed.

  Lemma stored_update_ty_unique : forall s (Gstore G1 G2 : tenv) t1 t2,
      stored_update s = true -> type_of Gstore G1 s t1 -> type_of Gstore G2 s t2 -> t1 = t2.
  Proof.
    unfold stored_update; intros * H. apply Bool.andb_true_iff in H as [ H _ ].
    apply from_stored_ty_unique. exact H.
  Qed.

  (* What p picks has one type, whatever the local variables *)
  Definition fixes_type (p : expr -> bool) : Prop :=
    forall s (Gstore G1 G2 : tenv) t1 t2, p s = true -> type_of Gstore G1 s t1 -> type_of Gstore G2 s t2 -> t1 = t2.

  Theorem share_one_sound : forall p name s,
      fixes_type p -> expr_rule_sound (locals := locals) (fun e => share_one p name e s).
  Proof.
    unfold expr_rule_sound, share_one; intros p name s H_p Gstore Genv e t H_Gs H_Ge H_e.
    set (x := fresh_from (List.length (names_in e)) name (names_in e)).
    destruct (p s && negb (free_immut_in x e) && Nat.leb 2 (shared s x e) && evaluates s x e) eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [ [ [ H_s H_x ] H_n ] _ ].
    apply Bool.negb_true_iff in H_x. apply PeanoNat.Nat.leb_le in H_n.
    destruct (shared_typed s x e Gstore Genv t H_e ltac:(lia)) as [ ts H_ts ].
    split.
    1:{ econstructor; [ exact H_ts | ]. apply share_ty; [ | exact H_x | exact H_e ].
        intros G t' H'. eapply H_p; [ exact H_s | exact H' | exact H_ts ]. }
    intros store env _ _. cbn [interp_expr]. apply share_sem; [ exact H_x | reflexivity ].
  Qed.

  Lemma share_all_sound : forall p name l,
      fixes_type p -> expr_rule_sound (locals := locals) (fun e => fold_left (share_one p name) l e).
  Proof.
    intros p name l H_p. induction l as [ | s l IHl ]; cbn [fold_left].
    1: intros ? ? e t _ _ H; split; [ exact H | intros; reflexivity ].
    change (fun e => fold_left (share_one p name) l (share_one p name e s))
      with (Basics.compose (fun e => fold_left (share_one p name) l e) (fun e => share_one p name e s)).
    apply expr_rule_sound_compose; [ exact IHl | apply share_one_sound; exact H_p ].
  Qed.

  Lemma share_head_sound : forall p name, fixes_type p -> expr_rule_sound (locals := locals) (share_head p name).
  Proof.
    unfold expr_rule_sound, share_head; intros.
    apply (share_all_sound p name (subterms_where p e)); assumption.
  Qed.

  Theorem share_lookups_head_sound : expr_rule_sound (locals := locals) share_lookups_head.
  Proof.
    apply share_head_sound. exact stored_lookup_ty_unique.
  Qed.

  Theorem share_updates_head_sound : expr_rule_sound (locals := locals) share_updates_head.
  Proof.
    apply share_head_sound. exact stored_update_ty_unique.
  Qed.
End WithMap.
