Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils fiat2.Substitute
  fiat2.TransfSound fiat2.TransfUtils.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import List String Permutation Sorted.
Import ListNotations.

Fixpoint value_at (v : value) (p : list string) : option value :=
  match p with
  | nil => Some v
  | f :: p' => match v with
               | VRecord rv => match access_record rv f with
                               | Success v' => value_at v' p'
                               | Failure _ => None
                               end
               | _ => None
               end
  end.

Fixpoint replace_loc (x h : string) (e : expr) : expr :=
  match e with
  | EVar y => EVar y
  | ELoc y => if String.eqb y x then EVar h else ELoc y
  | EAtom a => EAtom a
  | EUnop o e => EUnop o (replace_loc x h e)
  | EBinop o e1 e2 => EBinop o (replace_loc x h e1) (replace_loc x h e2)
  | ETernop o e1 e2 e3 => ETernop o (replace_loc x h e1) (replace_loc x h e2) (replace_loc x h e3)
  | EIf e1 e2 e3 => EIf (replace_loc x h e1) (replace_loc x h e2) (replace_loc x h e3)
  | ELet e1 y e2 => ELet (replace_loc x h e1) y (replace_loc x h e2)
  | EFlatmap tag e1 y e2 => EFlatmap tag (replace_loc x h e1) y (replace_loc x h e2)
  | EFold e1 e2 y z e3 => EFold (replace_loc x h e1) (replace_loc x h e2) y z (replace_loc x h e3)
  | EACFold ag e => EACFold ag (replace_loc x h e)
  | EACIFold ag e => EACIFold ag (replace_loc x h e)
  | ERecord l => ERecord (List.map (fun p => (fst p, replace_loc x h (snd p))) l)
  | EAccess e s => EAccess (replace_loc x h e) s
  | EOptMatch e e_none y e_some => EOptMatch (replace_loc x h e) (replace_loc x h e_none) y (replace_loc x h e_some)
  | ESort tag e => ESort tag (replace_loc x h e)
  end.

Fixpoint binders (e : expr) : list string :=
  match e with
  | EVar _ | ELoc _ | EAtom _ => nil
  | EUnop _ e | EACFold _ e | EACIFold _ e | EAccess e _ | ESort _ e => binders e
  | EBinop _ e1 e2 => binders e1 ++ binders e2
  | ETernop _ e1 e2 e3 | EIf e1 e2 e3 => binders e1 ++ binders e2 ++ binders e3
  | ELet e1 y e2 | EFlatmap _ e1 y e2 => y :: binders e1 ++ binders e2
  | EFold e1 e2 y z e3 => y :: z :: binders e1 ++ binders e2 ++ binders e3
  | ERecord l => fold_right (fun p acc => binders (snd p) ++ acc) nil l
  | EOptMatch e e_none y e_some => y :: binders e ++ binders e_none ++ binders e_some
  end.

Fixpoint loc_in (x : string) (e : expr) : bool :=
  match e with
  | EVar _ | EAtom _ => false
  | ELoc y => String.eqb x y
  | EUnop _ e | EACFold _ e | EACIFold _ e | EAccess e _ | ESort _ e => loc_in x e
  | EBinop _ e1 e2 => loc_in x e1 || loc_in x e2
  | ETernop _ e1 e2 e3 | EIf e1 e2 e3 => loc_in x e1 || loc_in x e2 || loc_in x e3
  | ELet e1 _ e2 | EFlatmap _ e1 _ e2 => loc_in x e1 || loc_in x e2
  | EFold e1 e2 _ _ e3 => loc_in x e1 || loc_in x e2 || loc_in x e3
  | ERecord l => existsb (fun p => loc_in x (snd p)) l
  | EOptMatch e e_none _ e_some => loc_in x e || loc_in x e_none || loc_in x e_some
  end.

Fixpoint access_path (e : expr) (p : list string) : expr :=
  match p with
  | nil => e
  | f :: p => access_path (EAccess e f) p
  end.

Definition inv_mentions (x : string) (i : invariant) : bool :=
  match i with
  | ConstraintInv tbl _ _ cond => String.eqb tbl x || loc_in x cond
  | IndexInv tbl _ _ _ _ => String.eqb tbl x
  end.

(* Whether i holds once x is assigned e, decided before the assignment *)
Definition inv_guard (x : string) (e : expr) (i : invariant) : expr :=
  match i with
  | ConstraintInv tbl path row cond =>
      let h := fresh_var "_new" (row :: binders cond) in
      let acc := fresh_var "_acc" (h :: row :: nil) in
      let src := if String.eqb tbl x then EVar h else ELoc tbl in
      ELet e h (EFold (access_path src path) (EAtom (ABool true)) row acc
                  (EIf (replace_loc x h cond) (EVar acc) (EAtom (ABool false))))
  | IndexInv tbl id_path aux_path hole to_idx =>
      let h := "_new" in
      let src := if String.eqb tbl x then EVar h else ELoc tbl in
      ELet e h (EBinop OEq (access_path src aux_path) (ELet (access_path src id_path) hole to_idx))
  end.

Definition erase_atom (a : atom) : atom :=
  match a with
  | ANil _ => ANil None
  | ANone _ => ANone None
  | AEmptyDict dk _ => AEmptyDict dk None
  | AEmptyBag _ => AEmptyBag None
  | AEmptySet _ => AEmptySet None
  | a => a
  end.

(* Recognition compares expressions with their type annotations erased, as
   typecheck fills them in guards but not in invariants *)
Fixpoint erase_annot (e : expr) : expr :=
  match e with
  | EVar x => EVar x
  | ELoc x => ELoc x
  | EAtom a => EAtom (erase_atom a)
  | EUnop o e => EUnop o (erase_annot e)
  | EBinop o e1 e2 => EBinop o (erase_annot e1) (erase_annot e2)
  | ETernop o e1 e2 e3 => ETernop o (erase_annot e1) (erase_annot e2) (erase_annot e3)
  | EIf e1 e2 e3 => EIf (erase_annot e1) (erase_annot e2) (erase_annot e3)
  | ELet e1 x e2 => ELet (erase_annot e1) x (erase_annot e2)
  | EFlatmap tag e1 x e2 => EFlatmap tag (erase_annot e1) x (erase_annot e2)
  | EFold e1 e2 x y e3 => EFold (erase_annot e1) (erase_annot e2) x y (erase_annot e3)
  | EACFold ag e => EACFold ag (erase_annot e)
  | EACIFold ag e => EACIFold ag (erase_annot e)
  | ERecord l => ERecord (List.map (fun p => (fst p, erase_annot (snd p))) l)
  | EAccess e s => EAccess (erase_annot e) s
  | EOptMatch e e_none x e_some => EOptMatch (erase_annot e) (erase_annot e_none) x (erase_annot e_some)
  | ESort tag e => ESort tag (erase_annot e)
  end.

Section WithMap.
  Notation value := (value).
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Definition inv_holds (store : locals) (i : invariant) : Prop :=
    match i with
    | ConstraintInv tbl path row cond =>
        match map.get store tbl with
        | Some v => match value_at v path with
                    | Some (VList rows) =>
                        Forall (fun r => interp_expr store (map.put map.empty row r) cond = VBool true) rows
                    | _ => False
                    end
        | None => False
        end
    | IndexInv tbl id_path aux_path hole to_idx =>
        match map.get store tbl with
        | Some v => match value_at v id_path, value_at v aux_path with
                    | Some v_id, Some v_aux =>
                        v_aux = interp_expr map.empty (map.put map.empty hole v_id) to_idx
                    | _, _ => False
                    end
        | None => False
        end
    end.

  Definition holds_all (store : locals) (ictx : list invariant) : Prop :=
    Forall (inv_holds store) ictx.

  Inductive maintains_invs (Gstore Genv : tenv) (ictx : list invariant)
    : (locals -> locals -> Prop) -> command -> Prop :=
  | MICSkip path_cond : maintains_invs Gstore Genv ictx path_cond CSkip
  | MICSeq path_cond c1 c2 :
    maintains_invs Gstore Genv ictx path_cond c1 ->
    maintains_invs Gstore Genv ictx (fun _ _ => True) c2 ->
    maintains_invs Gstore Genv ictx path_cond (CSeq c1 c2)
  | MICLet path_cond e t x c :
    type_of Gstore Genv e t ->
    maintains_invs Gstore (map.put Genv x t) ictx (fun _ _ => True) c ->
    maintains_invs Gstore Genv ictx path_cond (CLet e x c)
  | MICLetMut path_cond e t x ot invs c :
    type_of Gstore Genv e t ->
    type_annot_ok ot t ->
    maintains_invs (map.put Gstore x t) Genv (invs ++ ictx) (fun _ _ => True) c ->
    Forall (inv_wf (map.put Gstore x t)) invs ->
    map.get Gstore x = None ->
    (forall store env,
        path_cond store env -> holds_all store ictx ->
        locals_wf Gstore store -> locals_wf Genv env ->
        holds_all (map.put store x (interp_expr store env e)) invs) ->
    maintains_invs Gstore Genv ictx path_cond (CLetMut e x ot invs c)
  | MICAssign path_cond x t e :
    map.get Gstore x = Some t ->
    type_of Gstore Genv e t ->
    (forall store env,
        path_cond store env -> holds_all store ictx ->
        locals_wf Gstore store -> locals_wf Genv env ->
        holds_all (map.put store x (interp_expr store env e)) ictx) ->
    maintains_invs Gstore Genv ictx path_cond (CAssign x e)
  | MICIf path_cond e c1 c2 :
    type_of Gstore Genv e TBool ->
    maintains_invs Gstore Genv ictx
      (fun store env => path_cond store env /\ interp_expr store env e = VBool true) c1 ->
    maintains_invs Gstore Genv ictx
      (fun store env => path_cond store env /\ interp_expr store env e = VBool false) c2 ->
    maintains_invs Gstore Genv ictx path_cond (CIf e c1 c2)
  | MICForeach path_cond e t x c :
    type_of Gstore Genv e (TList t) ->
    maintains_invs Gstore (map.put Genv x t) ictx (fun _ _ => True) c ->
    maintains_invs Gstore Genv ictx path_cond (CForeach e x c).

  Lemma maintains_invs__well_typed : forall Gstore Genv ictx path_cond c,
      maintains_invs Gstore Genv ictx path_cond c -> well_typed Gstore Genv c.
  Proof.
    induction 1; econstructor; eauto.
  Qed.

  Lemma Forall2_access_record_type_of_value : forall l tl s v t,
      Forall2 (fun p tp => fst p = fst tp /\ type_of_value (snd p) (snd tp)) l tl ->
      access_record l s = Success v -> access_record tl s = Success t ->
      type_of_value v t.
  Proof.
    induction 1 as [ | [ s0 v0 ] [ s1 t1 ] l tl [ E_s H_v ] _ IH ]; cbn in *;
      intros H_l H_tl; try discriminate.
    subst s1. destruct (String.eqb s s0).
    1: injection H_l as <-; injection H_tl as <-; assumption.
    1: eauto.
  Qed.

  Lemma value_at_type_of_value : forall p v t v' t',
      type_of_value v t -> type_at t p = Some t' -> value_at v p = Some v' ->
      type_of_value v' t'.
  Proof.
    induction p as [ | f p IH ]; cbn; intros v t v' t' H_v H_t H_p.
    1: injection H_t as <-; injection H_p as <-; assumption.
    destruct t; try discriminate.
    lazymatch type of H_t with
    | match access_record ?tl f with _ => _ end = _ =>
        destruct (access_record tl f) eqn:E_t; try discriminate
    end.
    destruct v; try discriminate.
    lazymatch type of H_p with
    | match access_record ?rv f with _ => _ end = _ =>
        destruct (access_record rv f) eqn:E_v; try discriminate
    end.
    inversion H_v; subst.
    eapply IH; [ | eassumption | eassumption ].
    eapply Forall2_access_record_type_of_value; eassumption.
  Qed.

  Lemma locals_wf_empty : forall (l : locals), locals_wf map.empty l.
  Proof.
    unfold locals_wf; intros. rewrite map.get_empty in *; discriminate.
  Qed.

  (* What an invariant says depends only on the mutable variables it is
     typed against. *)
  Lemma inv_holds__locals_equiv : forall Gstore i (store store' : locals),
      tenv_wf Gstore -> inv_wf Gstore i -> locals_wf Gstore store ->
      locals_equiv Gstore store store' ->
      inv_holds store i -> inv_holds store' i.
  Proof.
    intros * H_Gs H_i H_store H_eq H.
    destruct H_i as [ tbl path row cond t row_ty H_get H_at H_cond
                    | tbl id_path aux_path hole to_idx t t_id t_aux H_get H_id H_aux H_ti ];
      cbn [inv_holds] in *.
    all: rewrite <- (H_eq _ _ H_get).
    2: assumption.
    assert (H_row_ty : type_wf row_ty).
    1:{ assert (H_t : type_wf t) by (eapply H_Gs; eassumption).
        pose proof (type_at_wf _ _ _ H_t H_at) as H_wf.
        inversion H_wf; assumption. }
    pose proof (H_store _ _ H_get) as H_v.
    destruct (map.get store tbl) as [ v | ]; try contradiction.
    destruct (value_at v path) as [ [] | ] eqn:E_p; try contradiction.
    eapply value_at_type_of_value in E_p as H_rows; [ | eassumption | eassumption ].
    inversion H_rows as [ | | | | | ? ? H_all | | | | | ]; subst.
    rewrite Forall_forall in *. intros r H_r.
    assert (H_Genv : tenv_wf (map.put map.empty row row_ty))
      by (apply tenv_wf_step; [ apply tenv_wf_empty | assumption ]).
    assert (H_env : locals_wf (map.put map.empty row row_ty) (map.put map.empty row r))
      by (apply locals_wf_step; [ apply locals_wf_empty | auto ]).
    rewrite (interp_expr__locals_equiv _ _ _ _ H_Gs H_Genv H_cond _ _ _ _
               H_store H_env H_eq (locals_equiv_refl _ _)).
    apply H; assumption.
  Qed.

  Lemma inv_wf_weaken : forall Gstore Gstore' i,
      map_incl Gstore Gstore' -> inv_wf Gstore i -> inv_wf Gstore' i.
  Proof.
    intros * H_incl H_i. inversion H_i; subst; econstructor; eauto.
    eapply type_of_strengthen; eauto using map_incl_refl.
  Qed.

  Lemma locals_wf_put_fresh : forall Gstore (store : locals) x t,
      map.get Gstore x = None ->
      locals_wf (map.put Gstore x t) store -> locals_wf Gstore store.
  Proof.
    unfold locals_wf; intros * H_x H_wf y ty H_y.
    apply H_wf. rewrite map.get_put_diff; congruence.
  Qed.

  Theorem maintains_invs__holds_all : forall Gstore Genv ictx path_cond c,
      tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
      maintains_invs Gstore Genv ictx path_cond c ->
      forall store env,
        path_cond store env ->
        locals_wf Gstore store -> locals_wf Genv env ->
        holds_all store ictx -> holds_all (interp_command store env c) ictx.
  Proof.
    intros * H_Gs H_Ge H_ictx H.
    induction H; cbn [interp_command]; intros store env H_pc H_store H_env H_holds.
    (* CSkip *)
    1: assumption.
    (* CSeq *)
    1:{ apply IHmaintains_invs2; auto.
        eapply command_type_sound; eauto using maintains_invs__well_typed. }
    (* CLet *)
    1:{ apply IHmaintains_invs; auto.
        1: apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ].
        1: apply locals_wf_step; [ assumption | eapply type_sound; eauto ]. }
    (* CLetMut: the outer invariants cannot mention x, so they are unaffected
       both by its introduction and by its removal *)
    1:{ assert (H_Gs' : tenv_wf (map.put Gstore x t))
          by (apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]).
        assert (H_ictx' : Forall (inv_wf (map.put Gstore x t)) ictx).
        1:{ eapply Forall_impl; [ | exact H_ictx ]. intros.
            eapply inv_wf_weaken; [ | eassumption ].
            apply map_incl_step_r; [ apply map_incl_refl | assumption ]. }
        set (store' := map.put store x (interp_expr store env e)).
        assert (H_store' : locals_wf (map.put Gstore x t) store')
          by (apply locals_wf_step; [ assumption | eapply type_sound; eauto ]).
        assert (H_c : holds_all (interp_command store' env c) (invs ++ ictx)).
        1:{ apply IHmaintains_invs; auto.
            1: apply Forall_app; auto.
            apply Forall_app; split.
            1: lazymatch goal with
               | H_init : forall _ _, _ -> _ -> _ -> _ -> holds_all _ invs |- _ =>
                   apply H_init; assumption
               end.
            eapply Forall_impl; [ | apply Forall_and; [ exact H_ictx | exact H_holds ] ].
            intros i [ H_i H_h ].
            eapply inv_holds__locals_equiv; [ | eassumption | eassumption | | eassumption ];
              auto.
            unfold locals_equiv; intros y ty H_y. subst store'.
            rewrite map.get_put_diff; congruence. }
        apply Forall_app in H_c as [ _ H_c ].
        assert (H_wf_c : locals_wf Gstore (interp_command store' env c)).
        1:{ eapply locals_wf_put_fresh; [ eassumption | ].
            eapply command_type_sound; eauto using maintains_invs__well_typed. }
        eapply Forall_impl; [ | apply Forall_and; [ exact H_ictx | exact H_c ] ].
        intros i [ H_i H_h ].
        eapply inv_holds__locals_equiv; [ | eassumption | eassumption | | eassumption ]; auto.
        unfold locals_equiv; intros y ty H_y.
        rewrite Properties.map.get_update_diff; congruence. }
    (* CAssign *)
    1: lazymatch goal with
       | H_obl : forall _ _, _ -> _ -> _ -> _ -> holds_all _ ictx |- _ =>
           apply H_obl; assumption
       end.
    (* CIf: each branch runs under the outcome of the test *)
    1:{ apply_type_sound e. invert_type_of_value.
        lazymatch goal with H: VBool _ = interp_expr _ _ e |- _ => symmetry in H end.
        destruct b.
        1: apply IHmaintains_invs1; auto.
        1: apply IHmaintains_invs2; auto. }
    (* CForeach: the body runs once per row, each in a different store *)
    1:{ apply_type_sound e. invert_type_of_value.
        lazymatch goal with H: type_of_value _ _ |- _ => clear H end.
        lazymatch goal with H: VList _ = interp_expr _ _ e |- _ => clear H end.
        clear H_pc.
        generalize dependent store. induction l; cbn; auto; intros.
        invert_Forall. apply IHl; auto.
        2:{ apply IHmaintains_invs; eauto with fiat2_hints. }
        eapply command_type_sound.
        5: apply locals_wf_step. all: eauto with fiat2_hints.
        eapply maintains_invs__well_typed; eauto. }
  Qed.

  Definition ictx_equiv (Gstore : tenv) (ictx ictx' : list invariant) : Prop :=
    forall store, locals_wf Gstore store -> holds_all store ictx <-> holds_all store ictx'.

  Lemma ictx_equiv_app : forall Gstore x t invs ictx ictx',
      map.get Gstore x = None ->
      ictx_equiv Gstore ictx ictx' ->
      ictx_equiv (map.put Gstore x t) (invs ++ ictx) (invs ++ ictx').
  Proof.
    unfold ictx_equiv, holds_all; intros * H_x H_eq store H_store.
    apply locals_wf_put_fresh in H_store; [ | assumption ].
    rewrite !Forall_app, H_eq by assumption. reflexivity.
  Qed.

  Lemma maintains_invs_ictx_equiv : forall Gstore Genv ictx path_cond c,
      maintains_invs Gstore Genv ictx path_cond c ->
      tenv_wf Gstore -> tenv_wf Genv ->
      forall ictx', ictx_equiv Gstore ictx ictx' ->
      maintains_invs Gstore Genv ictx' path_cond c.
  Proof.
    induction 1; intros H_Gs H_Ge ictx' H_eq.
    all: econstructor; eauto.
    (* CLet *)
    1: apply IHmaintains_invs; auto;
    apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ].
    (* CLetMut *)
    1:{ apply IHmaintains_invs; [ | assumption | apply ictx_equiv_app; assumption ].
        apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]. }
    1:{ intros * H_pc H_h H_store H_env.
        lazymatch goal with
        | H_init : forall _ _, _ -> _ -> _ -> _ -> holds_all _ invs |- _ => apply H_init
        end; auto.
        apply H_eq; assumption. }
    (* CAssign *)
    1:{ intros * H_pc H_h H_store H_env. apply H_eq.
        1:{ unfold locals_wf; intros y ty H_y. destruct (String.eqb y x) eqn:E.
            1:{ apply String.eqb_eq in E; subst. rewrite map.get_put_same.
                rewrite H in H_y; injection H_y as <-. eapply type_sound; eauto. }
            1:{ apply String.eqb_neq in E. rewrite map.get_put_diff by assumption.
                apply H_store; assumption. } }
        lazymatch goal with
        | H_obl : forall _ _, _ -> _ -> _ -> _ -> holds_all _ ictx |- _ => apply H_obl
        end; auto.
        apply H_eq; assumption. }
    (* CForeach *)
    1:{ apply IHmaintains_invs; auto.
        apply tenv_wf_step; [ assumption | ].
        apply type_of__type_wf in H; [ | assumption | assumption ].
        inversion H; assumption. }
  Qed.

  (* A transformation is sound if it keeps the invariant context of the
     command it is handed maintained, and computes the same stores wherever
     that context holds. *)
  Definition inv_transf_sound (f : tenv -> tenv -> command -> command) : Prop :=
    forall (Gstore Genv : tenv) ictx path_cond c,
      tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
      maintains_invs Gstore Genv ictx path_cond c ->
      maintains_invs Gstore Genv ictx path_cond (f Gstore Genv c) /\
        forall (store env : locals),
          path_cond store env -> locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
          interp_command store env (f Gstore Genv c) = interp_command store env c.

  Lemma inv_transf_sound_compose : forall f g,
      inv_transf_sound f -> inv_transf_sound g ->
      inv_transf_sound (fun Gstore Genv => Basics.compose (f Gstore Genv) (g Gstore Genv)).
  Proof.
    unfold inv_transf_sound; intros * H_f H_g * H_Gs H_Ge H_ictx H_c.
    apply H_g in H_c as [ H_c H_sem_g ]; auto.
    apply H_f in H_c as [ H_c H_sem_f ]; auto.
    split; [ exact H_c | ].
    intros. unfold Basics.compose. rewrite H_sem_f, H_sem_g; auto.
  Qed.

  Lemma replace_loc_sem : forall x h v e (store env : locals),
      ~ In h (binders e) -> map.get env h = Some v ->
      interp_expr store env (replace_loc x h e) = interp_expr (map.put store x v) env e.
  Proof.
    intros x h v e. induction e using expr_IH; intros store env H_h H_env; cbn [replace_loc binders] in *.
    all: cbn [In] in H_h; repeat rewrite in_app_iff in H_h.
    all: cbn [interp_expr].
    1: reflexivity.
    1:{ destruct (String.eqb x0 x) eqn:E; rewrite ?eqb_eq, ?eqb_neq in E; subst; cbn [interp_expr];
        unfold get_local.
        1: rewrite map.get_put_same, H_env; reflexivity.
        1: rewrite map.get_put_diff by congruence; reflexivity. }
    1: reflexivity.
    all: try (rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3 by (auto; intuition idtac); reflexivity).
    (* ELet *)
    1:{ rewrite IHe1 by (try assumption; intuition idtac). apply IHe2; [ intuition idtac | ].
        rewrite map.get_put_diff by intuition congruence. assumption. }
    (* EFlatmap *)
    1:{ rewrite IHe1 by (try assumption; intuition idtac).
        destruct tag; destruct (interp_expr (map.put store x v) env e1); try reflexivity.
        all: erewrite flat_map_ext; [ reflexivity | intros; cbn beta ].
        all: rewrite IHe2; [ reflexivity | intuition idtac | ].
        all: try (rewrite map.get_put_diff by intuition congruence; exact H_env).
        all: exact H_env. }
    (* EFold *)
    1:{ rewrite IHe1, IHe2 by (try assumption; intuition idtac).
        destruct (interp_expr (map.put store x v) env e1); try reflexivity.
        apply fold_right_ext; intros.
        apply IHe3; [ intuition idtac | ].
        rewrite !map.get_put_diff by intuition congruence. assumption. }
    (* ERecord *)
    1:{ do 2 f_equal. rewrite map_map. apply map_ext_in.
        intros [ s e ] H_in. cbn. f_equal.
        rewrite Forall_forall in H. apply (H (s, e)); [ exact H_in | | exact H_env ].
        intro contra. apply H_h. clear H H_h. induction l as [ | p l IH ]; cbn in *; [ contradiction | ].
        rewrite in_app_iff. destruct H_in as [ -> | H_in ]; [ left; exact contra | right; apply IH; exact H_in ]. }
    (* EOptMatch *)
    1:{ rewrite IHe1 by (try assumption; intuition idtac).
        destruct (interp_expr (map.put store x v) env e1) as [ | | | [ v' | ] | | | | | | ]; try reflexivity.
        1:{ apply IHe3; [ intuition idtac | ].
            rewrite map.get_put_diff by intuition congruence. assumption. }
        1: apply IHe2; intuition idtac. }
  Qed.

  Lemma loc_in_false_sem : forall x v e (store env : locals),
      loc_in x e = false ->
      interp_expr (map.put store x v) env e = interp_expr store env e.
  Proof.
    intros x v e. induction e using expr_IH; intros store env H_x; cbn [loc_in] in H_x; cbv beta in *.
    all: repeat rewrite Bool.orb_false_iff in H_x.
    all: cbn [interp_expr].
    all: try (rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3 by tauto; reflexivity).
    (* ELoc *)
    1:{ unfold get_local. rewrite map.get_put_diff; [ reflexivity | ].
        intro; subst; rewrite eqb_refl in H_x; discriminate. }
    (* EFlatmap *)
    1:{ rewrite IHe1 by tauto.
        destruct tag; destruct (interp_expr store env e1); try reflexivity.
        all: erewrite flat_map_ext; [ reflexivity | intros; cbn beta ].
        all: rewrite IHe2 by tauto; reflexivity. }
    (* EFold *)
    1:{ rewrite IHe1, IHe2 by tauto.
        destruct (interp_expr store env e1); try reflexivity.
        apply fold_right_ext; intros. apply IHe3; tauto. }
    (* ERecord *)
    1:{ do 2 f_equal. apply map_ext_in. intros [ s e ] H_in. f_equal.
        rewrite Forall_forall in H. apply (H (s, e) H_in).
        cbn [snd]. destruct (loc_in x e) eqn:E; [ | reflexivity ].
        rewrite <- H_x. symmetry. apply existsb_exists. exists (s, e); auto. }
    (* EOptMatch *)
    1:{ rewrite IHe1 by tauto.
        destruct (interp_expr store env e1) as [ | | | [ v' | ] | | | | | | ]; try reflexivity.
        1: apply IHe3; tauto.
        1: apply IHe2; tauto. }
  Qed.

  Lemma inv_holds_put_unmentioned : forall x v i (store : locals),
      inv_mentions x i = false ->
      inv_holds (map.put store x v) i <-> inv_holds store i.
  Proof.
    intros * H_x. destruct i as [ tbl path row cond | tbl id_path aux_path hole to_idx ];
      cbn [inv_mentions inv_holds] in *.
    all: rewrite ?Bool.orb_false_iff in H_x.
    all: rewrite map.get_put_diff by (intro; subst; rewrite eqb_refl in H_x; intuition discriminate).
    2: reflexivity.
    destruct (map.get store tbl) as [ v' | ]; [ | reflexivity ].
    destruct (value_at v' path) as [ [] | ]; try reflexivity.
    split; apply Forall_impl; intros r H_r.
    all: rewrite loc_in_false_sem in * by tauto; assumption.
  Qed.

  Lemma interp_access_path : forall p e (store env : locals) v,
      value_at (interp_expr store env e) p = Some v ->
      interp_expr store env (access_path e p) = v.
  Proof.
    induction p as [ | f p IH ]; cbn; intros e store env v H.
    1: injection H as ->; reflexivity.
    apply IH. cbn [interp_expr].
    destruct (interp_expr store env e); try discriminate.
    destruct (access_record l f) eqn:E; try discriminate.
    rewrite (access_record__record_proj _ _ _ E). assumption.
  Qed.

  Lemma access_path_ty : forall p (Gstore Genv : tenv) e t t',
      type_of Gstore Genv e t -> type_at t p = Some t' -> type_of Gstore Genv (access_path e p) t'.
  Proof.
    induction p as [ | f p IH ]; cbn; intros * H_e H_p.
    1: injection H_p as <-; exact H_e.
    destruct t; try discriminate.
    destruct (access_record l f) eqn:E; try discriminate.
    eapply IH; [ econstructor; eassumption | exact H_p ].
  Qed.

  Lemma access_path_ty_inv : forall p (Gstore Genv : tenv) e t',
      type_of Gstore Genv (access_path e p) t' -> exists t, type_of Gstore Genv e t /\ type_at t p = Some t'.
  Proof.
    induction p as [ | f p IH ]; cbn; intros * H.
    1: eauto.
    apply IH in H as (t & H_e & H_p).
    inversion H_e; subst. exists (TRecord tl); split; [ assumption | ].
    cbn. lazymatch goal with H : access_record tl f = Success _ |- _ => rewrite H end. exact H_p.
  Qed.

  (* The stored index of an IndexInv has the type of its definition, applied
     to the rows it is defined from *)
  Lemma index_inv_ty : forall (Gstore Genv : tenv) tbl id_path aux_path h ti t_id,
      inv_wf Gstore (IndexInv tbl id_path aux_path h ti) ->
      type_of Gstore Genv (access_path (ELoc tbl) id_path) t_id ->
      exists t_aux, type_of Gstore Genv (access_path (ELoc tbl) aux_path) t_aux /\
                      type_of map.empty (map.put map.empty h t_id) ti t_aux.
  Proof.
    intros * H_wf H_id. inversion H_wf; subst.
    apply access_path_ty_inv in H_id as (t' & H_loc & H_at).
    inversion H_loc; subst.
    lazymatch goal with
    | H : map.get Gstore tbl = Some _, H' : map.get Gstore tbl = Some _ |- _ =>
        rewrite H in H'; injection H' as <-
    end.
    lazymatch goal with
    | H : type_at ?t id_path = Some _, H' : type_at ?t id_path = Some _ |- _ =>
        rewrite H in H'; injection H' as <-
    end.
    eexists; split; [ eapply access_path_ty; [ constructor; eassumption | eassumption ] | eassumption ].
  Qed.

  Lemma index_inv_sem : forall tbl id_path aux_path h ti (store env : locals),
      inv_holds store (IndexInv tbl id_path aux_path h ti) ->
      interp_expr store env (access_path (ELoc tbl) aux_path) =
        interp_expr map.empty (map.put map.empty h (interp_expr store env (access_path (ELoc tbl) id_path))) ti.
  Proof.
    intros * H. cbn [inv_holds] in H.
    destruct (map.get store tbl) as [ v | ] eqn:E; [ | contradiction ].
    destruct (value_at v id_path) as [ v_id | ] eqn:E_id; [ | contradiction ].
    destruct (value_at v aux_path) as [ v_aux | ] eqn:E_aux; [ | contradiction ].
    assert (E_loc : interp_expr store env (ELoc tbl) = v) by (cbn; unfold get_local; rewrite E; reflexivity).
    rewrite (interp_access_path _ _ _ _ v_aux), (interp_access_path _ _ _ _ v_id) by (rewrite E_loc; assumption).
    exact H.
  Qed.

  Lemma Forall2_access_record_Success : forall A B (P : A -> B -> Prop) l tl s t,
      Forall2 (fun p tp => fst p = fst tp /\ P (snd p) (snd tp)) l tl ->
      access_record tl s = Success t ->
      exists v, access_record l s = Success v.
  Proof.
    induction 1 as [ | [ s0 v0 ] [ s1 t1 ] l tl [ E_s _ ] _ IH ]; cbn in *; intros H_tl; try discriminate.
    subst s1. destruct (String.eqb s s0); eauto.
  Qed.

  Lemma value_at_typed : forall p v t t',
      type_of_value v t -> type_at t p = Some t' ->
      exists v', value_at v p = Some v' /\ type_of_value v' t'.
  Proof.
    induction p as [ | f p IH ]; cbn; intros v t t' H_v H_t.
    1: injection H_t as <-; eauto.
    destruct t; try discriminate.
    lazymatch type of H_t with
    | match access_record ?tl f with _ => _ end = _ =>
        destruct (access_record tl f) eqn:E_t; try discriminate
    end.
    inversion H_v; subst.
    lazymatch goal with H : Forall2 _ _ _ |- _ =>
      destruct (Forall2_access_record_Success _ _ _ _ _ _ _ H E_t) as [ v1 E_v ];
      pose proof (Forall2_access_record_type_of_value _ _ _ _ _ H E_v E_t) end.
    rewrite E_v. eapply IH; eassumption.
  Qed.

  Lemma locals_wf_put_typed : forall Gstore (store : locals) x t v,
      locals_wf Gstore store -> map.get Gstore x = Some t -> type_of_value v t ->
      locals_wf Gstore (map.put store x v).
  Proof.
    unfold locals_wf; intros * H_wf H_x H_v y ty H_y.
    destruct (String.eqb y x) eqn:E; rewrite ?eqb_eq, ?eqb_neq in *; subst.
    1: rewrite map.get_put_same; rewrite H_x in H_y; injection H_y as <-; assumption.
    1: rewrite map.get_put_diff by assumption; apply H_wf; assumption.
  Qed.

  Lemma fold_right_all_iff : forall (f : value -> value -> value) (b : value -> bool) l,
      (forall r a, In r l -> f r a = if b r then a else VBool false) ->
      fold_right f (VBool true) l = VBool true <-> Forall (fun r => b r = true) l.
  Proof.
    induction l as [ | r l IH ]; cbn; intros H.
    1: split; auto.
    rewrite H by auto. rewrite Forall_cons_iff.
    destruct (b r).
    1: rewrite IH by auto; intuition idtac.
    1: split; [ discriminate | intuition discriminate ].
  Qed.

  Lemma Forall_iff_typed : forall (rows : list value) (P Q : value -> Prop) t,
      Forall (fun r => type_of_value r t) rows ->
      (forall r, type_of_value r t -> P r <-> Q r) ->
      Forall P rows <-> Forall Q rows.
  Proof.
    intros * H_rows H_iff. rewrite !Forall_forall in *.
    split; intros H r H_r; apply H_iff; auto.
  Qed.

  Lemma guard_src_value : forall Gstore tbl ttbl x h v (store env : locals),
      locals_wf Gstore store -> map.get Gstore tbl = Some ttbl ->
      exists vt, map.get (map.put store x v) tbl = Some vt /\
                   interp_expr store (map.put env h v) (if String.eqb tbl x then EVar h else ELoc tbl) = vt.
  Proof.
    intros * H_store H_get.
    destruct (String.eqb tbl x) eqn:E; rewrite ?eqb_eq, ?eqb_neq in E; subst.
    1:{ exists v. rewrite map.get_put_same. cbn [interp_expr]. unfold get_local.
        rewrite map.get_put_same. auto. }
    1:{ pose proof (H_store _ _ H_get) as H_v.
        destruct (map.get store tbl) as [ vt | ] eqn:E_t; try contradiction.
        exists vt. rewrite map.get_put_diff by assumption.
        cbn [interp_expr]. unfold get_local. rewrite E_t. auto. }
  Qed.

  Theorem inv_guard_iff : forall Gstore Genv x t e i (store env : locals),
      tenv_wf Gstore -> tenv_wf Genv -> inv_wf Gstore i ->
      map.get Gstore x = Some t -> type_of Gstore Genv e t ->
      locals_wf Gstore store -> locals_wf Genv env ->
      interp_expr store env (inv_guard x e i) = VBool true <->
        inv_holds (map.put store x (interp_expr store env e)) i.
  Proof.
    intros * H_Gs H_Ge H_i H_x H_e H_store H_env.
    assert (H_v : type_of_value (interp_expr store env e) t) by (eapply type_sound; eauto).
    destruct H_i as [ tbl path row cond ttbl row_ty H_get H_at H_cond
                    | tbl id_path aux_path hole to_idx ttbl t_id t_aux H_get H_id H_aux H_ti ];
      cbn [inv_guard].
    1:{ set (h := fresh_var "_new" (row :: binders cond)).
        set (acc := fresh_var "_acc" (h :: row :: nil)).
        pose proof (fresh_var_is_fresh "_new" (row :: binders cond)) as H_h; fold h in H_h.
        pose proof (fresh_var_is_fresh "_acc" (h :: row :: nil)) as H_acc; fold acc in H_acc.
        cbn [In] in H_h, H_acc.
        cbn [interp_expr inv_holds].
        set (v := interp_expr store env e) in *.
        assert (H_store' : locals_wf Gstore (map.put store x v)) by (eapply locals_wf_put_typed; eauto).
        destruct (guard_src_value Gstore tbl ttbl x h v store env H_store H_get) as [ vt [ E_vt E_src ] ].
        rewrite E_vt.
        pose proof (H_store' _ _ H_get) as H_vt; rewrite E_vt in H_vt.
        destruct (value_at_typed _ _ _ _ H_vt H_at) as [ vr [ E_vr H_vr ] ].
        inversion H_vr as [ | | | | | rows ? H_rows | | | | | ]; subst.
        rewrite E_vr.
        rewrite (interp_access_path _ _ _ _ (VList rows)) by exact E_vr.
        assert (H_row_ty : type_wf row_ty).
        1:{ assert (H_t : type_wf ttbl) by (eapply H_Gs; eassumption).
            pose proof (type_at_wf _ _ _ H_t H_at) as H_wf.
            inversion H_wf; assumption. }
        assert (H_Grow : tenv_wf (map.put map.empty row row_ty))
          by (apply tenv_wf_step; [ apply tenv_wf_empty | assumption ]).
        set (b := fun r => match interp_expr (map.put store x v) (map.put map.empty row r) cond with
                           | VBool bb => bb
                           | _ => false
                           end).
        cbn [interp_atom].
        rewrite fold_right_all_iff with (b := b).
        1:{ apply Forall_iff_typed with (t := row_ty); [ assumption | ].
            intros r H_r. subst b; cbn beta.
            assert (H_c : type_of_value (interp_expr (map.put store x v) (map.put map.empty row r) cond) TBool).
            1:{ eapply type_sound; eauto. apply locals_wf_step; [ apply locals_wf_empty | assumption ]. }
            inversion H_c as [ | bb E_c | | | | | | | | | ].
            split; [ intros ->; reflexivity | intro H; injection H; auto ]. }
        1:{ intros r a H_r. cbn [interp_expr].
            assert (H_hrow : h <> row) by (intro E; apply H_h; left; symmetry; exact E).
            assert (H_hacc : h <> acc) by (intro E; apply H_acc; left; exact E).
            assert (H_rowacc : row <> acc) by (intro E; apply H_acc; right; left; exact E).
            rewrite (replace_loc_sem x h v); [ | tauto | ].
            2: rewrite map.get_put_diff, map.get_put_diff, map.get_put_same by assumption; reflexivity.
            rewrite (interp_expr__locals_equiv _ _ _ _ H_Gs H_Grow H_cond
                       (map.put store x v) (map.put map.empty row r) (map.put store x v)
                       (map.put (map.put (map.put env h v) row r) acc a) H_store').
            2: apply locals_wf_step; [ apply locals_wf_empty | rewrite Forall_forall in H_rows; auto ].
            2: apply locals_equiv_refl.
            2:{ unfold locals_equiv; intros y ty H_y.
                destruct (String.eqb y row) eqn:E_y; rewrite ?eqb_eq, ?eqb_neq in E_y; subst.
                1: rewrite (map.get_put_diff _ row a acc H_rowacc), !map.get_put_same; reflexivity.
                1: rewrite map.get_put_diff, map.get_empty in H_y by assumption; discriminate. }
            subst b; cbn beta.
            assert (H_c : type_of_value (interp_expr (map.put store x v) (map.put map.empty row r) cond) TBool)
              by (eapply type_sound; eauto; apply locals_wf_step;
                  [ apply locals_wf_empty | rewrite Forall_forall in H_rows; auto ]).
            destruct (interp_expr (map.put store x v) (map.put map.empty row r) cond) as [ | bb | | | | | | | | ];
              try (inversion H_c; fail).
            destruct bb; cbn [interp_expr interp_atom]; [ | reflexivity ].
            unfold get_local. rewrite map.get_put_same. reflexivity. } }
    1:{ cbn [interp_expr inv_holds interp_binop].
        set (v := interp_expr store env e) in *.
        assert (H_store' : locals_wf Gstore (map.put store x v)) by (eapply locals_wf_put_typed; eauto).
        destruct (guard_src_value Gstore tbl ttbl x "_new" v store env H_store H_get) as [ vt [ E_vt E_src ] ].
        rewrite E_vt.
        pose proof (H_store' _ _ H_get) as H_vt; rewrite E_vt in H_vt.
        destruct (value_at_typed _ _ _ _ H_vt H_id) as [ v_id [ E_id H_vid ] ].
        destruct (value_at_typed _ _ _ _ H_vt H_aux) as [ v_aux [ E_aux _ ] ].
        rewrite E_id, E_aux.
        rewrite (interp_access_path _ _ _ _ v_aux), (interp_access_path _ _ _ _ v_id)
          by (rewrite E_src; eassumption).
        assert (H_tid : type_wf t_id)
          by (apply (type_at_wf id_path ttbl t_id); [ eapply H_Gs; exact H_get | exact H_id ]).
        rewrite (interp_expr__locals_equiv _ _ _ _ tenv_wf_empty
                   (tenv_wf_step _ _ tenv_wf_empty H_tid hole) H_ti
                   map.empty (map.put map.empty hole v_id) store
                   (map.put (map.put env "_new" v) hole v_id)).
        2: apply locals_wf_empty.
        2: apply locals_wf_step; [ apply locals_wf_empty | assumption ].
        2: unfold locals_equiv; intros y ty H_y; rewrite map.get_empty in H_y; discriminate.
        2:{ unfold locals_equiv; intros y ty H_y.
            destruct (String.eqb y hole) eqn:E_y; rewrite ?eqb_eq, ?eqb_neq in E_y; subst.
            1: rewrite !map.get_put_same; reflexivity.
            1: rewrite map.get_put_diff, map.get_empty in H_y by assumption; discriminate. }
        split.
        1: intro H; injection H as H; apply value_eqb_eq; assumption.
        1: intros ->; rewrite value_eqb_refl; reflexivity. }
  Qed.

  Lemma maintains_invs_path_cond_impl : forall Gstore Genv ictx path_cond c,
      maintains_invs Gstore Genv ictx path_cond c ->
      forall path_cond' : locals -> locals -> Prop,
        (forall store env, path_cond' store env -> holds_all store ictx ->
                           locals_wf Gstore store -> locals_wf Genv env -> path_cond store env) ->
        maintains_invs Gstore Genv ictx path_cond' c.
  Proof.
    induction 1; intros path_cond' H_imp.
    all: econstructor; eauto.
    1: apply IHmaintains_invs1. 2: apply IHmaintains_invs2.
    all: intros * [ H_pc H_e ] H_h H_store H_env; split; eauto.
  Qed.

  Lemma holds_all_incl : forall (store : locals) ictx ictx',
      incl ictx' ictx -> holds_all store ictx -> holds_all store ictx'.
  Proof.
    unfold holds_all; intros. eapply incl_Forall; eassumption.
  Qed.

  Lemma holds_all_put_fresh : forall Gstore x v ictx (store : locals),
      tenv_wf Gstore -> Forall (inv_wf Gstore) ictx -> locals_wf Gstore store ->
      map.get Gstore x = None ->
      holds_all store ictx -> holds_all (map.put store x v) ictx.
  Proof.
    intros * H_Gs H_ictx H_store H_x H_h.
    eapply Forall_impl; [ | apply Forall_and; [ exact H_ictx | exact H_h ] ].
    intros i [ H_i H_hi ].
    eapply inv_holds__locals_equiv; [ | eassumption | eassumption | | eassumption ]; auto.
    unfold locals_equiv; intros y ty H_y.
    rewrite map.get_put_diff; congruence.
  Qed.

  Fixpoint fold_command_with_ictx (fe : list invariant -> tenv -> expr -> expr)
    (fc : list invariant -> tenv -> command -> command)
    (ictx : list invariant) (Gstore : tenv) (c : command) : command :=
    fc ictx Gstore
      match c with
      | CSkip => CSkip
      | CSeq c1 c2 => CSeq (fold_command_with_ictx fe fc ictx Gstore c1) (fold_command_with_ictx fe fc ictx Gstore c2)
      | CLet e x c => CLet (fold_expr (fe ictx Gstore) e) x (fold_command_with_ictx fe fc ictx Gstore c)
      | CLetMut e x ot invs c =>
          CLetMut (fold_expr (fe ictx Gstore) e) x ot invs
            match ot with
            | Some t => fold_command_with_ictx fe fc (invs ++ ictx) (map.put Gstore x t) c
            | None => c
            end
      | CAssign x e => CAssign x (fold_expr (fe ictx Gstore) e)
      | CIf e c1 c2 =>
          CIf (fold_expr (fe ictx Gstore) e)
            (fold_command_with_ictx fe fc ictx Gstore c1) (fold_command_with_ictx fe fc ictx Gstore c2)
      | CForeach e x c => CForeach (fold_expr (fe ictx Gstore) e) x (fold_command_with_ictx fe fc ictx Gstore c)
      end.

  (* A rule may assume the invariant context it is handed holds of the store. *)
  Definition ictx_rule_sound (f : list invariant -> tenv -> expr -> expr) : Prop :=
    forall ictx (Gstore : tenv), tenv_wf Gstore -> Forall (inv_wf Gstore) ictx ->
      preserve_ty Gstore (f ictx Gstore) /\
        forall store : locals, holds_all store ictx -> preserve_sem Gstore store (f ictx Gstore).

  (* A gated rule whose transformation, which may read the context, is sound only where the context holds *)
  Lemma ictx_gated_dep_rule_sound : forall (p : list invariant -> tenv -> expr -> bool) (f : list invariant -> expr -> expr),
      (forall ictx (Gstore Genv : tenv) e t,
          tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
          p ictx Gstore e = true -> type_of Gstore Genv e t ->
          type_of Gstore Genv (f ictx e) t /\
            forall store env : locals,
              holds_all store ictx -> locals_wf Gstore store -> locals_wf Genv env ->
              interp_expr store env (f ictx e) = interp_expr store env e) ->
      ictx_rule_sound (fun ictx Gstore e => if p ictx Gstore e then f ictx e else e).
  Proof.
    unfold ictx_rule_sound, preserve_ty, preserve_sem; intros * H_f ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (p ictx Gstore e) eqn:E; [ apply (H_f ictx Gstore Genv e t); auto | exact H_e ]. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (p ictx Gstore e) eqn:E; [ apply (H_f ictx Gstore Genv e t); auto | reflexivity ]. }
  Qed.

  Lemma ictx_gated_rule_sound : forall (p : list invariant -> tenv -> expr -> bool) f,
      (forall ictx (Gstore Genv : tenv) e t,
          tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
          p ictx Gstore e = true -> type_of Gstore Genv e t ->
          type_of Gstore Genv (f e) t /\
            forall store env : locals,
              holds_all store ictx -> locals_wf Gstore store -> locals_wf Genv env ->
              interp_expr store env (f e) = interp_expr store env e) ->
      ictx_rule_sound (fun ictx Gstore e => if p ictx Gstore e then f e else e).
  Proof.
    intros * H_f. exact (ictx_gated_dep_rule_sound p (fun _ => f) H_f).
  Qed.

  (* A rule sound for each context it reads *)
  Lemma ictx_expr_transf_sound : forall (f : list invariant -> expr -> expr),
      (forall ictx, expr_transf_sound (locals := locals) (f ictx)) -> ictx_rule_sound (fun ictx _ => f ictx).
  Proof.
    unfold ictx_rule_sound, preserve_ty, preserve_sem, expr_transf_sound; intros * H_f ictx Gstore H_Gs _. split.
    1: intros e t Genv _ H_Ge H_e; apply H_f; auto.
    1: intros store _ e t Genv env _ H_Ge H_e H_str H_env; apply (H_f ictx Gstore Genv e t); auto.
  Qed.

  Lemma gated_rule_sound : forall (p : list invariant -> tenv -> expr -> bool) f,
      expr_transf_sound (locals := locals) f ->
      ictx_rule_sound (fun ictx Gstore e => if p ictx Gstore e then f e else e).
  Proof.
    unfold expr_transf_sound; intros * H_f. apply ictx_gated_rule_sound.
    intros * H_Gs H_Ge _ _ H_e. split; [ apply H_f; auto | intros; apply (H_f Gstore Genv e t); auto ].
  Qed.

  Lemma expr_transf__ictx_rule_sound : forall f,
      expr_transf_sound (locals := locals) f -> ictx_rule_sound (fun _ _ => f).
  Proof.
    intros * H_f. exact (gated_rule_sound (fun _ _ _ => true) f H_f).
  Qed.

  Lemma id_rule_sound : ictx_rule_sound (fun _ _ e => e).
  Proof.
    unfold ictx_rule_sound, preserve_ty, preserve_sem; auto.
  Qed.

  (* A command rule is handed part of the context the command maintains, and
     must be sound in the whole of it *)
  Definition ictx_cmd_rule_sound (f : list invariant -> tenv -> command -> command) : Prop :=
    forall ictx0 ictx (Gstore Genv : tenv) path_cond c,
      incl ictx0 ictx -> tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
      maintains_invs Gstore Genv ictx path_cond c ->
      maintains_invs Gstore Genv ictx path_cond (f ictx0 Gstore c) /\
        forall store env,
          path_cond store env -> locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
          interp_command store env (f ictx0 Gstore c) = interp_command store env c.

  Lemma inv_transf__ictx_cmd_rule_sound : forall f,
      inv_transf_sound (fun _ _ => f) -> ictx_cmd_rule_sound (fun _ _ => f).
  Proof.
    unfold inv_transf_sound, ictx_cmd_rule_sound; intros * H_f; intros. apply H_f; assumption.
  Qed.

  Lemma id_cmd_rule_sound : ictx_cmd_rule_sound (fun _ _ c => c).
  Proof.
    unfold ictx_cmd_rule_sound; intros. split; [ assumption | reflexivity ].
  Qed.

  (* The written expression of an assignment may be rewritten assuming the
     context holds both before and after the assignment *)
  Definition assign_rule_sound (f : list invariant -> string -> expr -> expr) : Prop :=
    forall ictx (Gstore Genv : tenv) x t e,
      tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
      map.get Gstore x = Some t -> type_of Gstore Genv e t ->
      type_of Gstore Genv (f ictx x e) t /\
        forall store env : locals,
          locals_wf Gstore store -> locals_wf Genv env ->
          holds_all store ictx -> holds_all (map.put store x (interp_expr store env e)) ictx ->
          interp_expr store env (f ictx x e) = interp_expr store env e.

  Definition assign_rule (f : list invariant -> string -> expr -> expr) (ictx : list invariant) (_ : tenv)
    (c : command) : command :=
    match c with
    | CAssign x e => CAssign x (f ictx x e)
    | _ => c
    end.

  Lemma assign_rule_sound__ictx_cmd_rule_sound : forall f,
      assign_rule_sound f -> ictx_cmd_rule_sound (assign_rule f).
  Proof.
    unfold assign_rule_sound, ictx_cmd_rule_sound; intros * H_f * H_incl H_Gs H_Ge H_ictx H_m.
    destruct c; try (split; [ exact H_m | intros; reflexivity ]). cbn [assign_rule].
    inversion H_m as [ | | | | ? ? t ? H_x H_e H_post | | ]; subst.
    assert (H_ictx0 : Forall (inv_wf Gstore) ictx0) by (eapply incl_Forall; eassumption).
    destruct (H_f ictx0 Gstore Genv x t e H_Gs H_Ge H_ictx0 H_x H_e) as [ H_e' H_sem ].
    assert (E : forall store env, path_cond store env -> locals_wf Gstore store -> locals_wf Genv env ->
                                  holds_all store ictx ->
                                  interp_expr store env (f ictx0 x e) = interp_expr store env e).
    { intros * H_pc H_store H_env H_h. apply H_sem; auto.
      1: eapply holds_all_incl; eassumption.
      eapply holds_all_incl; [ eassumption | apply H_post; assumption ]. }
    split.
    1:{ econstructor; [ exact H_x | exact H_e' | ].
        intros * H_pc H_h H_store H_env. rewrite E by assumption. apply H_post; assumption. }
    1:{ intros * H_pc H_store H_env H_h. cbn [interp_command]. rewrite E by assumption. reflexivity. }
  Qed.

  (* The expression whose value is at path p of the value of e *)
  Fixpoint field_at (e : expr) (p : list string) : option expr :=
    match p with
    | nil => Some e
    | f :: p =>
        match e with
        | ERecord fs => match access_record fs f with
                        | Success e' => field_at e' p
                        | Failure _ => None
                        end
        | _ => None
        end
    end.

  (* Rewrites with g the expressions at the leaves of the record literals of e *)
  Fixpoint map_fields (g : expr -> expr) (e : expr) : expr :=
    match e with
    | ERecord fs => ERecord (List.map (fun '(s, e) => (s, map_fields g e)) fs)
    | _ => g e
    end.

  Lemma access_record_map_snd : forall A B (h : A -> B) fs f a,
      access_record fs f = Success a ->
      access_record (List.map (fun '(s, e) => (s, h e)) fs) f = Success (h a).
  Proof.
    induction fs as [ | [ s e ] fs IH ]; cbn; intros * H; [ discriminate | ].
    destruct (String.eqb f s); [ injection H as <-; reflexivity | apply IH; exact H ].
  Qed.

  Lemma access_record_Forall2 : forall A B (P : A -> B -> Prop) fs tl f a,
      List.map fst fs = List.map fst tl -> Forall2 P (List.map snd fs) (List.map snd tl) ->
      access_record fs f = Success a -> exists b, P a b.
  Proof.
    induction fs as [ | [ s e ] fs IH ]; destruct tl as [ | [ s' b ] tl ]; cbn;
      intros * H_n H_F H; try discriminate.
    injection H_n as <- H_n. inversion H_F; subst.
    destruct (String.eqb f s); [ injection H as <-; eauto | eapply IH; eassumption ].
  Qed.

  Lemma field_at_sound : forall p e e' (Gstore Genv : tenv) t (store env : locals),
      type_of Gstore Genv e t -> field_at e p = Some e' ->
      value_at (interp_expr store env e) p = Some (interp_expr store env e').
  Proof.
    induction p as [ | f p IH ]; cbn [field_at value_at]; intros * H_e H.
    1: injection H as <-; reflexivity.
    destruct e; try discriminate. destruct (access_record l f) as [ e0 | ] eqn:E; try discriminate.
    inversion H_e; subst.
    lazymatch goal with
    | H1 : List.map fst _ = List.map fst ?tl, H2 : Forall2 _ _ _, H3 : Permutation ?tl _, H4 : NoDup _,
        H5 : StronglySorted _ _ |- _ => rename H1 into H_n, H2 into H_F, H3 into H_p, H4 into H_nd, H5 into H_s
    end.
    destruct (access_record_Forall2 _ _ _ _ _ _ _ H_n H_F E) as [ t0 H_e0 ].
    cbn [interp_expr].
    set (L := List.map (fun '(s, e) => (s, interp_expr store env e)) l).
    assert (E_L : access_record L f = Success (interp_expr store env e0)) by (apply access_record_map_snd; exact E).
    assert (H_nd' : NoDup (List.map fst L)).
    { replace (List.map fst L) with (List.map fst tl); [ exact H_nd | ].
      rewrite <- H_n. subst L. rewrite map_map. apply map_ext. intros [ ]; reflexivity. }
    rewrite <- (NoDup_Permutation_access_record f _ L (record_sort L) H_nd').
    2:{ apply access_record_sound in E_L. apply in_map with (f := fst) in E_L. exact E_L. }
    2: apply Permuted_record_sort.
    rewrite E_L. eapply IH; eassumption.
  Qed.

  Lemma map_fields_ty : forall g (Gstore Genv : tenv),
      (forall e t, type_of Gstore Genv e t -> type_of Gstore Genv (g e) t) ->
      forall e t, type_of Gstore Genv e t -> type_of Gstore Genv (map_fields g e) t.
  Proof.
    intros g Gstore Genv H_g. induction e using expr_IH; intros t H_e; cbn [map_fields]; auto.
    inversion H_e; subst.
    lazymatch goal with
    | H1 : List.map fst _ = List.map fst ?tl, H2 : Forall2 _ _ _, H3 : Permutation ?tl _, H4 : NoDup _,
        H5 : StronglySorted _ _ |- _ => rename H1 into H_n, H2 into H_F, H3 into H_p, H4 into H_nd, H5 into H_s
    end.
    econstructor; [ | | eassumption .. ].
    1: rewrite <- H_n, map_map; apply map_ext; intros [ ]; reflexivity.
    clear H_e H_n H_p H_nd H_s. generalize dependent tl.
    induction l as [ | [ s e ] l IHl ]; intros tl H_F; inversion H; subst; cbn in *.
    1: exact H_F.
    destruct tl as [ | [ s' t' ] tl ]; inversion H_F; subst. cbn. constructor; auto.
  Qed.

  Lemma map_fields_sem : forall g (Gstore Genv : tenv) (store env : locals),
      (forall e t, type_of Gstore Genv e t -> interp_expr store env (g e) = interp_expr store env e) ->
      forall e t, type_of Gstore Genv e t -> interp_expr store env (map_fields g e) = interp_expr store env e.
  Proof.
    intros g Gstore Genv store env H_g. induction e using expr_IH; intros t H_e; cbn [map_fields]; eauto.
    inversion H_e; subst.
    lazymatch goal with
    | H1 : List.map fst _ = List.map fst ?tl, H2 : Forall2 _ _ _, H3 : Permutation ?tl _, H4 : NoDup _,
        H5 : StronglySorted _ _ |- _ => rename H1 into H_n, H2 into H_F, H3 into H_p, H4 into H_nd, H5 into H_s
    end.
    cbn [interp_expr]. do 2 f_equal. rewrite map_map.
    clear H_e H_n H_p H_nd H_s. generalize dependent tl.
    induction l as [ | [ s e ] l IHl ]; intros tl H_F; inversion H; subst; cbn in *; [ reflexivity | ].
    destruct tl as [ | [ s' t' ] tl ]; inversion H_F; subst. f_equal; eauto.
    f_equal. eauto.
  Qed.

  Section WithRule.
    Context (f : list invariant -> tenv -> expr -> expr) (H_f : ictx_rule_sound f).

    Lemma fold_expr_ictx_ty : forall ictx (Gstore Genv : tenv) e t,
        tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
        type_of Gstore Genv e t -> type_of Gstore Genv (fold_expr (f ictx Gstore) e) t.
    Proof.
      intros * H_Gs H_Ge H_ictx H_e.
      apply fold_expr_preserve_ty; auto. apply H_f; auto.
    Qed.

    Lemma fold_expr_ictx_sem : forall ictx (Gstore Genv : tenv) e t (store env : locals),
        tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
        type_of Gstore Genv e t ->
        locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
        interp_expr store env (fold_expr (f ictx Gstore) e) = interp_expr store env e.
    Proof.
      intros * H_Gs H_Ge H_ictx H_e H_store H_env H_h.
      destruct (H_f ictx Gstore H_Gs H_ictx) as [ H_ty H_sem ].
      eapply fold_expr_preserve_sem; eauto.
    Qed.

    Context (fc : list invariant -> tenv -> command -> command) (H_fc : ictx_cmd_rule_sound fc).

    Ltac use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m :=
      let H_m' := fresh "H_m'" in
      let H_s := fresh "H_s" in
      destruct (H_fc _ _ _ _ _ _ H_incl H_Gs H_Ge H_ictx H_m) as [ H_m' H_s ];
      split; [ exact H_m' | intros store env H_pc H_store H_env H_h; rewrite H_s by assumption ];
      lazymatch goal with
      | H_i : incl ?i0 ?i, H_hi : holds_all ?st ?i |- _ =>
          assert (H_h0 : holds_all st i0) by (eapply holds_all_incl; eassumption)
      end.

    Lemma fold_command_with_ictx_sound' : forall Gstore Genv ictx path_cond c,
        maintains_invs Gstore Genv ictx path_cond c ->
        tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
        forall ictx0, incl ictx0 ictx ->
        maintains_invs Gstore Genv ictx path_cond (fold_command_with_ictx f fc ictx0 Gstore c) /\
          forall store env,
            path_cond store env -> locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
            interp_command store env (fold_command_with_ictx f fc ictx0 Gstore c) = interp_command store env c.
    Proof.
      induction 1; intros H_Gs H_Ge H_ictx ictx0 H_incl; cbn [fold_command_with_ictx].
      all: assert (H_ictx0 : Forall (inv_wf Gstore) ictx0) by (eapply incl_Forall; eassumption).
      (* CSkip *)
      1:{ use_cmd_rule H_incl H_Gs H_Ge H_ictx (MICSkip Gstore Genv ictx path_cond). reflexivity. }
      (* CSeq *)
      1:{ destruct (IHmaintains_invs1 H_Gs H_Ge H_ictx ictx0 H_incl) as [ H_m1 H_s1 ].
          destruct (IHmaintains_invs2 H_Gs H_Ge H_ictx ictx0 H_incl) as [ H_m2 H_s2 ].
          use_cmd_rule H_incl H_Gs H_Ge H_ictx (MICSeq Gstore Genv ictx path_cond _ _ H_m1 H_m2).
          cbn [interp_command]. rewrite H_s1 by assumption.
          apply H_s2; auto.
          1: eapply (command_type_sound Gstore Genv); eauto using maintains_invs__well_typed.
          eapply (maintains_invs__holds_all Gstore Genv); eauto. }
      (* CLet *)
      1:{ assert (H_Ge' : tenv_wf (map.put Genv x t))
            by (apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]).
          destruct (IHmaintains_invs H_Gs H_Ge' H_ictx ictx0 H_incl) as [ H_m1 H_s1 ].
          assert (H_m : maintains_invs Gstore Genv ictx path_cond
                          (CLet (fold_expr (f ictx0 Gstore) e) x (fold_command_with_ictx f fc ictx0 Gstore c)))
            by (econstructor; [ eapply fold_expr_ictx_ty; eauto | exact H_m1 ]).
          use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m.
          cbn [interp_command]. erewrite (fold_expr_ictx_sem _ Gstore Genv) by eauto.
          apply H_s1; auto.
          apply locals_wf_step; [ assumption | eapply type_sound; eauto ]. }
      (* CLetMut *)
      1:{ assert (H_init' : forall store env, path_cond store env -> holds_all store ictx ->
                              locals_wf Gstore store -> locals_wf Genv env ->
                              holds_all (map.put store x (interp_expr store env (fold_expr (f ictx0 Gstore) e))) invs).
          1:{ intros * H_pc H_h H_store H_env.
              erewrite (fold_expr_ictx_sem _ Gstore Genv); eauto using holds_all_incl. }
          destruct ot as [ t' | ].
          2:{ assert (H_m : maintains_invs Gstore Genv ictx path_cond
                              (CLetMut (fold_expr (f ictx0 Gstore) e) x None invs c))
                by (econstructor; [ eapply fold_expr_ictx_ty; eauto | exact I | eassumption .. ]).
              use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m.
              cbn [interp_command]. erewrite (fold_expr_ictx_sem _ Gstore Genv) by eauto. reflexivity. }
          cbn in *; subst t'.
          assert (H_Gs' : tenv_wf (map.put Gstore x t))
            by (apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]).
          assert (H_ictx' : Forall (inv_wf (map.put Gstore x t)) (invs ++ ictx)).
          1:{ apply Forall_app; split; [ assumption | ].
              eapply Forall_impl; [ | exact H_ictx ]. intros.
              eapply inv_wf_weaken; [ | eassumption ].
              apply map_incl_step_r; [ apply map_incl_refl | assumption ]. }
          assert (H_incl' : incl (invs ++ ictx0) (invs ++ ictx))
            by (apply incl_app; [ apply incl_appl, incl_refl | apply incl_appr; assumption ]).
          destruct (IHmaintains_invs H_Gs' H_Ge H_ictx' _ H_incl') as [ H_m1 H_s1 ].
          assert (H_m : maintains_invs Gstore Genv ictx path_cond
                          (CLetMut (fold_expr (f ictx0 Gstore) e) x (Some t) invs
                             (fold_command_with_ictx f fc (invs ++ ictx0) (map.put Gstore x t) c)))
            by (econstructor; [ eapply fold_expr_ictx_ty; eauto | reflexivity | exact H_m1 | eassumption .. ]).
          use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m.
          cbn [interp_command]. erewrite (fold_expr_ictx_sem _ Gstore Genv) by eauto.
          rewrite H_s1; auto.
          1: apply locals_wf_step; [ assumption | eapply type_sound; eauto ].
          apply Forall_app; split.
          1: lazymatch goal with
             | H_init : forall _ _, _ -> _ -> _ -> _ -> holds_all (map.put _ _ (interp_expr _ _ e)) invs |- _ =>
                 apply H_init; assumption
             end.
          apply (holds_all_put_fresh Gstore); assumption. }
      (* CAssign *)
      1:{ assert (H_m : maintains_invs Gstore Genv ictx path_cond (CAssign x (fold_expr (f ictx0 Gstore) e))).
          1:{ econstructor; [ eassumption | eapply fold_expr_ictx_ty; eauto | ].
              intros * H_pc H_h H_store H_env.
              erewrite (fold_expr_ictx_sem _ Gstore Genv); eauto using holds_all_incl. }
          use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m.
          cbn [interp_command]. erewrite (fold_expr_ictx_sem _ Gstore Genv) by eauto. reflexivity. }
      (* CIf: the rewritten test has the value of the original one *)
      1:{ destruct (IHmaintains_invs1 H_Gs H_Ge H_ictx ictx0 H_incl) as [ H_m1 H_s1 ].
          destruct (IHmaintains_invs2 H_Gs H_Ge H_ictx ictx0 H_incl) as [ H_m2 H_s2 ].
          assert (H_m : maintains_invs Gstore Genv ictx path_cond
                          (CIf (fold_expr (f ictx0 Gstore) e) (fold_command_with_ictx f fc ictx0 Gstore c1)
                             (fold_command_with_ictx f fc ictx0 Gstore c2))).
          1:{ econstructor; [ eapply fold_expr_ictx_ty; eauto | | ].
              1: eapply maintains_invs_path_cond_impl; [ exact H_m1 | ].
              2: eapply maintains_invs_path_cond_impl; [ exact H_m2 | ].
              all: intros * [ H_pc H_e ] H_h H_store H_env; split; [ assumption | ].
              all: erewrite <- (fold_expr_ictx_sem _ Gstore Genv); eauto using holds_all_incl. }
          use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m.
          cbn [interp_command]. erewrite (fold_expr_ictx_sem _ Gstore Genv) by eauto.
          apply_type_sound e. invert_type_of_value.
          lazymatch goal with H: VBool _ = interp_expr _ _ e |- _ => symmetry in H end.
          destruct b.
          1: apply H_s1; auto.
          1: apply H_s2; auto. }
      (* CForeach *)
      1:{ assert (H_Ge' : tenv_wf (map.put Genv x t)).
          1:{ apply tenv_wf_step; [ assumption | ].
              lazymatch goal with H : type_of _ _ _ (TList _) |- _ =>
                apply type_of__type_wf in H as H_wf; [ inversion H_wf; assumption | assumption | assumption ] end. }
          destruct (IHmaintains_invs H_Gs H_Ge' H_ictx ictx0 H_incl) as [ H_m1 H_s1 ].
          assert (H_m : maintains_invs Gstore Genv ictx path_cond
                          (CForeach (fold_expr (f ictx0 Gstore) e) x (fold_command_with_ictx f fc ictx0 Gstore c)))
            by (econstructor; [ eapply fold_expr_ictx_ty; eauto | exact H_m1 ]).
          use_cmd_rule H_incl H_Gs H_Ge H_ictx H_m.
          cbn [interp_command]. erewrite (fold_expr_ictx_sem _ Gstore Genv) by eauto.
          apply_type_sound e. invert_type_of_value.
          lazymatch goal with H: VList _ = interp_expr _ _ e |- _ => symmetry in H end.
          lazymatch goal with H: type_of_value (interp_expr _ _ e) _ |- _ => clear H end.
          lazymatch goal with H: interp_expr _ _ e = VList _ |- _ => clear H end.
          clear H_pc H_h0.
          lazymatch goal with H : Forall _ ?l |- context[fold_left _ ?l _] =>
            generalize dependent store; induction H; cbn [fold_left]; intros; auto end.
          rewrite H_s1; auto.
          2: apply locals_wf_step; auto.
          apply IHForall; auto.
          1: eapply (command_type_sound Gstore (map.put Genv x t)); eauto using maintains_invs__well_typed;
             apply locals_wf_step; auto.
          eapply (maintains_invs__holds_all Gstore (map.put Genv x t)); eauto; try apply locals_wf_step; auto.
          all: exact I. }
    Qed.
  End WithRule.

  Theorem fold_command_with_ictx_sound : forall fe fc,
      ictx_rule_sound fe -> ictx_cmd_rule_sound fc ->
      inv_transf_sound (fun Gstore _ c => fold_command_with_ictx fe fc nil Gstore c).
  Proof.
    unfold inv_transf_sound; intros * H_fe H_fc * H_Gs H_Ge H_ictx H_c.
    exact (fold_command_with_ictx_sound' fe H_fe fc H_fc Gstore Genv ictx _ c H_c H_Gs H_Ge H_ictx nil (incl_nil_l _)).
  Qed.

  (* Applies a pass to the binder of tbl, which is unique since mutable
     variables are not shadowed *)
  Fixpoint at_letmut (tbl : string) (f : tenv -> command -> command) (Gstore : tenv) (c : command) : command :=
    match c with
    | CSkip => CSkip
    | CSeq c1 c2 => CSeq (at_letmut tbl f Gstore c1) (at_letmut tbl f Gstore c2)
    | CLet e x c1 => CLet e x (at_letmut tbl f Gstore c1)
    | CLetMut e x ot invs c1 =>
        if String.eqb x tbl then f Gstore c
        else match ot with
             | Some t => CLetMut e x ot invs (at_letmut tbl f (map.put Gstore x t) c1)
             | None => c
             end
    | CAssign x e => CAssign x e
    | CIf e c1 c2 => CIf e (at_letmut tbl f Gstore c1) (at_letmut tbl f Gstore c2)
    | CForeach e x c1 => CForeach e x (at_letmut tbl f Gstore c1)
    end.

  Section WithPass.
    Context (tbl : string) (f : tenv -> command -> command).
    Context (H_f : inv_transf_sound (fun Gstore _ c => f Gstore c)).

    Lemma at_letmut_maintains : forall Gstore Genv ictx path_cond c,
        maintains_invs Gstore Genv ictx path_cond c ->
        tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
        maintains_invs Gstore Genv ictx path_cond (at_letmut tbl f Gstore c).
    Proof.
      induction 1; intros H_Gs H_Ge H_ictx; cbn [at_letmut].
      (* CSkip *)
      1: constructor.
      (* CSeq *)
      1: constructor; auto.
      (* CLet *)
      1:{ econstructor; [ eassumption | ].
          apply IHmaintains_invs; auto.
          apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]. }
      (* CLetMut *)
      1:{ assert (H_m : maintains_invs Gstore Genv ictx path_cond (CLetMut e x ot invs c))
            by (econstructor; eassumption).
          destruct (String.eqb x tbl).
          1: exact (proj1 (H_f Gstore Genv ictx path_cond _ H_Gs H_Ge H_ictx H_m)).
          destruct ot as [ t' | ]; [ | exact H_m ].
          cbn in *; subst t'.
          econstructor; [ eassumption | reflexivity | | eassumption | eassumption | eassumption ].
          apply IHmaintains_invs; auto.
          1: apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ].
          apply Forall_app; split; [ assumption | ].
          eapply Forall_impl; [ | exact H_ictx ]. intros.
          eapply inv_wf_weaken; [ | eassumption ].
          apply map_incl_step_r; [ apply map_incl_refl | assumption ]. }
      (* CAssign *)
      1: econstructor; eassumption.
      (* CIf *)
      1: constructor; auto.
      (* CForeach *)
      1:{ econstructor; [ eassumption | ].
          apply IHmaintains_invs; auto.
          apply tenv_wf_step; [ assumption | ].
          lazymatch goal with H : type_of _ _ _ (TList _) |- _ =>
            apply type_of__type_wf in H as H_wf; [ inversion H_wf; assumption | assumption | assumption ] end. }
    Qed.

    Lemma at_letmut_sem : forall Gstore Genv ictx path_cond c,
        maintains_invs Gstore Genv ictx path_cond c ->
        tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
        forall store env,
          path_cond store env -> locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
          interp_command store env (at_letmut tbl f Gstore c) = interp_command store env c.
    Proof.
      induction 1; intros H_Gs H_Ge H_ictx store env H_pc H_store H_env H_h; cbn [at_letmut].
      (* CSkip *)
      1: reflexivity.
      (* CSeq *)
      1:{ cbn [interp_command]. rewrite IHmaintains_invs1 by auto.
          apply IHmaintains_invs2; auto.
          1: eapply (command_type_sound Gstore Genv); eauto using maintains_invs__well_typed.
          eapply (maintains_invs__holds_all Gstore Genv); eauto. }
      (* CLet *)
      1:{ cbn [interp_command]. apply IHmaintains_invs; auto.
          1: apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ].
          apply locals_wf_step; [ assumption | eapply type_sound; eauto ]. }
      (* CLetMut *)
      1:{ assert (H_m : maintains_invs Gstore Genv ictx path_cond (CLetMut e x ot invs c))
            by (econstructor; eassumption).
          destruct (String.eqb x tbl).
          1: exact (proj2 (H_f Gstore Genv ictx path_cond _ H_Gs H_Ge H_ictx H_m) store env H_pc H_store H_env H_h).
          destruct ot as [ t' | ]; [ | reflexivity ].
          cbn in *; subst t'. cbn [interp_command].
          assert (H_Gs' : tenv_wf (map.put Gstore x t))
            by (apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]).
          rewrite IHmaintains_invs; auto.
          1:{ apply Forall_app; split; [ assumption | ].
              eapply Forall_impl; [ | exact H_ictx ]. intros.
              eapply inv_wf_weaken; [ | eassumption ].
              apply map_incl_step_r; [ apply map_incl_refl | assumption ]. }
          1: apply locals_wf_step; [ assumption | eapply type_sound; eauto ].
          apply Forall_app; split.
          1: lazymatch goal with
             | H_init : forall _ _, _ -> _ -> _ -> _ -> holds_all _ invs |- _ => apply H_init; assumption
             end.
          apply (holds_all_put_fresh Gstore); assumption. }
      (* CAssign *)
      1: reflexivity.
      (* CIf *)
      1:{ cbn [interp_command].
          apply_type_sound e. invert_type_of_value.
          lazymatch goal with H: VBool _ = interp_expr _ _ e |- _ => symmetry in H end.
          destruct b.
          1: apply IHmaintains_invs1; auto.
          1: apply IHmaintains_invs2; auto. }
      (* CForeach *)
      1:{ cbn [interp_command].
          apply_type_sound e. invert_type_of_value.
          lazymatch goal with H: VList _ = interp_expr _ _ e |- _ => symmetry in H end.
          assert (H_Ge' : tenv_wf (map.put Genv x t)).
          1:{ apply tenv_wf_step; [ assumption | ].
              lazymatch goal with H : type_of _ _ _ (TList _) |- _ =>
                apply type_of__type_wf in H as H_wf; [ inversion H_wf; assumption | assumption | assumption ] end. }
          lazymatch goal with H: type_of_value (interp_expr _ _ e) _ |- _ => clear H end.
          lazymatch goal with H: interp_expr _ _ e = VList _ |- _ => clear H end.
          clear H_pc.
          lazymatch goal with H : Forall _ ?l |- context[fold_left _ ?l _] =>
            generalize dependent store; induction H; cbn [fold_left]; intros; auto end.
          rewrite IHmaintains_invs; auto.
          2: apply locals_wf_step; auto.
          apply IHForall; auto.
          1: eapply (command_type_sound Gstore (map.put Genv x t)); eauto using maintains_invs__well_typed;
             apply locals_wf_step; auto.
          eapply (maintains_invs__holds_all Gstore (map.put Genv x t)); eauto; try apply locals_wf_step; auto.
          all: exact I. }
    Qed.
  End WithPass.

  Theorem at_letmut_sound : forall tbl f,
      inv_transf_sound (fun Gstore _ c => f Gstore c) ->
      inv_transf_sound (fun Gstore _ c => at_letmut tbl f Gstore c).
  Proof.
    unfold inv_transf_sound at 2; intros * H_f * H_Gs H_Ge H_ictx H_c.
    split.
    1: exact (at_letmut_maintains tbl f H_f Gstore Genv ictx _ c H_c H_Gs H_Ge H_ictx).
    intros. apply (at_letmut_sem tbl f H_f Gstore Genv ictx _ c H_c H_Gs H_Ge H_ictx); auto.
  Qed.

  Section WithWtPass.
    Context (tbl : string) (f : tenv -> command -> command).
    Context (H_f : transf_sound (locals := locals) (fun Gstore _ c => f Gstore c)).

    Lemma at_letmut_wt : forall Gstore Genv c,
        well_typed Gstore Genv c -> tenv_wf Gstore -> tenv_wf Genv ->
        well_typed Gstore Genv (at_letmut tbl f Gstore c).
    Proof.
      induction 1; intros H_Gs H_Ge; cbn [at_letmut].
      (* CSkip *)
      1: constructor.
      (* CSeq *)
      1: constructor; auto.
      (* CLet *)
      1:{ econstructor; [ eassumption | ].
          apply IHwell_typed; auto.
          apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]. }
      (* CLetMut *)
      1:{ assert (H_wt : well_typed Gstore Genv (CLetMut e x ot invs c)) by (econstructor; eassumption).
          destruct (String.eqb x tbl).
          1: exact (proj1 (H_f Gstore Genv _ H_Gs H_Ge H_wt)).
          destruct ot as [ t' | ]; [ | exact H_wt ].
          cbn in *; subst t'.
          econstructor; [ eassumption | reflexivity | | eassumption | eassumption ].
          apply IHwell_typed; auto.
          apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ]. }
      (* CAssign *)
      1: econstructor; eassumption.
      (* CIf *)
      1: constructor; auto.
      (* CForeach *)
      1:{ econstructor; [ eassumption | ].
          apply IHwell_typed; auto.
          apply tenv_wf_step; [ assumption | ].
          lazymatch goal with H : type_of _ _ _ (TList _) |- _ =>
            apply type_of__type_wf in H as H_wf; [ inversion H_wf; assumption | assumption | assumption ] end. }
    Qed.

    Lemma at_letmut_wt_sem : forall Gstore Genv c,
        well_typed Gstore Genv c -> tenv_wf Gstore -> tenv_wf Genv ->
        forall store env, locals_wf Gstore store -> locals_wf Genv env ->
          interp_command store env (at_letmut tbl f Gstore c) = interp_command store env c.
    Proof.
      induction 1; intros H_Gs H_Ge store env H_store H_env; cbn [at_letmut].
      (* CSkip *)
      1: reflexivity.
      (* CSeq *)
      1:{ cbn [interp_command]. rewrite IHwell_typed1 by auto.
          apply IHwell_typed2; auto.
          eapply (command_type_sound Gstore Genv); eauto. }
      (* CLet *)
      1:{ cbn [interp_command]. apply IHwell_typed; auto.
          1: apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ].
          apply locals_wf_step; [ assumption | eapply type_sound; eauto ]. }
      (* CLetMut *)
      1:{ assert (H_wt : well_typed Gstore Genv (CLetMut e x ot invs c)) by (econstructor; eassumption).
          destruct (String.eqb x tbl).
          1: exact (proj2 (H_f Gstore Genv _ H_Gs H_Ge H_wt) store env H_store H_env).
          destruct ot as [ t' | ]; [ | reflexivity ].
          cbn in *; subst t'. cbn [interp_command].
          rewrite IHwell_typed; auto.
          1: apply tenv_wf_step; [ assumption | eapply type_of__type_wf; [ | | eassumption ]; assumption ].
          apply locals_wf_step; [ assumption | eapply type_sound; eauto ]. }
      (* CAssign *)
      1: reflexivity.
      (* CIf *)
      1:{ cbn [interp_command].
          apply_type_sound e. invert_type_of_value.
          lazymatch goal with H: VBool _ = interp_expr _ _ e |- _ => symmetry in H end.
          destruct b.
          1: apply IHwell_typed1; auto.
          1: apply IHwell_typed2; auto. }
      (* CForeach *)
      1:{ cbn [interp_command].
          apply_type_sound e. invert_type_of_value.
          lazymatch goal with H: VList _ = interp_expr _ _ e |- _ => symmetry in H end.
          assert (H_Ge' : tenv_wf (map.put Genv x t)).
          1:{ apply tenv_wf_step; [ assumption | ].
              lazymatch goal with H : type_of _ _ _ (TList _) |- _ =>
                apply type_of__type_wf in H as H_wf; [ inversion H_wf; assumption | assumption | assumption ] end. }
          lazymatch goal with H: type_of_value (interp_expr _ _ e) _ |- _ => clear H end.
          lazymatch goal with H: interp_expr _ _ e = VList _ |- _ => clear H end.
          lazymatch goal with H : Forall _ ?l |- context[fold_left _ ?l _] =>
            generalize dependent store; induction H; cbn [fold_left]; intros; auto end.
          rewrite IHwell_typed; auto.
          2: apply locals_wf_step; auto.
          apply IHForall; auto.
          eapply (command_type_sound Gstore (map.put Genv x t)); eauto.
          apply locals_wf_step; auto. }
    Qed.
  End WithWtPass.

  Theorem at_letmut_wt_sound : forall tbl f,
      transf_sound (locals := locals) (fun Gstore _ c => f Gstore c) ->
      transf_sound (locals := locals) (fun Gstore _ c => at_letmut tbl f Gstore c).
  Proof.
    unfold transf_sound at 2; intros * H_f * H_Gs H_Ge H_c.
    split.
    1: exact (at_letmut_wt tbl f H_f Gstore Genv c H_c H_Gs H_Ge).
    intros. apply (at_letmut_wt_sem tbl f H_f Gstore Genv c H_c H_Gs H_Ge); auto.
  Qed.

  Lemma interp_erase_annot : forall e (store env : locals),
      interp_expr store env (erase_annot e) = interp_expr store env e.
  Proof.
    induction e using expr_IH; intros store env; cbn [erase_annot interp_expr].
    all: try (rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; reflexivity).
    (* EAtom *)
    1: destruct a; reflexivity.
    (* EFlatmap *)
    1:{ rewrite IHe1.
        destruct tag; destruct (interp_expr store env e1); try reflexivity.
        all: erewrite flat_map_ext; [ reflexivity | intros; cbn beta ].
        all: rewrite IHe2; reflexivity. }
    (* EFold *)
    1:{ rewrite IHe1, IHe2.
        destruct (interp_expr store env e1); try reflexivity.
        apply fold_right_ext; intros. apply IHe3. }
    (* ERecord *)
    1:{ do 2 f_equal. rewrite map_map. apply map_ext_in.
        intros [ s e ] H_in. cbn [fst snd]. f_equal.
        rewrite Forall_forall in H. apply (H (s, e) H_in). }
    (* EOptMatch *)
    1:{ rewrite IHe1.
        destruct (interp_expr store env e1) as [ | | | [ v' | ] | | | | | | ]; try reflexivity.
        1: apply IHe3.
        1: apply IHe2. }
  Qed.
End WithMap.
