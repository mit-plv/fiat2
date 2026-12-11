Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.constraint.Surface fiat2.constraint.GuardRules
  fiat2.index.IndexInterface fiat2.index.CompoIndex fiat2.index.DictIndex fiat2.index.ListIndex fiat2.index.RangeIndex fiat2.index.MinIndex fiat2.index.TrigramIndex fiat2.index.UniqueIndex fiat2.index.CountIndex fiat2.index.GridIndex fiat2.index.NestIndex fiat2.index.Cleanup fiat2.index.ShareLookup
  fiat2.rules.CollectionTransf fiat2.rules.BoolTransf fiat2.rules.EraseField fiat2.rules.KeyRecord fiat2.rules.OrientEq fiat2.rules.SplitAnd fiat2.rules.FlatmapTransf.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import List String ZArith DecimalString DecimalNat FinFun.

(* The compiler: typecheck the elaborated program, run the passes that keep the
   invariant context, then the passes that only keep well-typedness. *)

Variant index_choice :=
  DictIdx (attr : string) | ListIdx (attr : string) | RangeIdx (attr : string) | UniqIdx (ks : list string) | TriIdx (attr pk seps : string)
  | CountIdx (ks : list string) | GridIdx (ax ay : string) (cs : Z) | NestIdx (a b : string) | MinIdx (attr : string).

Definition index_of (ic : index_choice) : IndexInterface.index :=
  match ic with
  | DictIdx attr => dict_idx Unranged attr
  | ListIdx attr => list_idx attr
  | RangeIdx attr => dict_idx Ranged attr
  | UniqIdx ks => uniq_idx ks
  | TriIdx attr pk seps => tri_idx attr pk seps
  | CountIdx ks => count_idx ks
  | GridIdx ax ay cs => grid_idx ax ay cs
  | NestIdx a b => nest_idx a b
  | MinIdx attr => min_idx attr
  end.

Definition tag_of (n : nat) : string := String.append "idx" (NilEmpty.string_of_uint (Nat.to_uint n)).

Fixpoint idxs_from (n : nat) (ics : list index_choice) : list (string * IndexInterface.index) :=
  match ics with
  | nil => nil
  | ic :: ics => (tag_of n, index_of ic) :: idxs_from (S n) ics
  end.

(* The rules of the pipeline *)
Variant rule :=
  | AnnotateCollection | PushDownCollection | SetFilterBag | KeyRecord | OrientEq | SwapFlatmapIf | IfIntoFlatmap | SplitAnd
  | DictSnoc | FoldCons | DictDelete | DictRemove | DictUpdate | DictLookup | DictRead
  | ListDelete | ListRemove | ListLookup | ListRead | RangeLookup | RangeWrite | MinKey
  | UniqUpdate | UniqUpdateWhere | UniqDelete | UniqCrossDelete | UniqDeleteWhere | UniqLookup | UniqRead
  | TriLookup | TriContains | TriDelete | TriRead | UniqScan
  | CountLookup | CountRead | CountDelete | CountKeyDelete | CountSub
  | GridRemove | GridUpdate | GridNear | GridRead
  | NestWrite | NestLookup | NestRange | NestRead
  | MinCons | MinWrite | MinSkip | MinRead | MinSkipDelete (tbl attr : string)
  | CreateIdxs (tbl : string) (ics : list index_choice).

(* Rewrites that never slow a program down, all run in this order after the chosen rules *)
Variant cleanup :=
  | ReuseLookup | KeepProbedKey | KeepKey | KeepKeyRows | SameBucket | SingleRow | SingleListRow | UnusedLet | SomeId
  | AndTrue | IfConst | ShareUpdates | ShareLookups.

Definition cleanups : list cleanup :=
  ReuseLookup :: KeepProbedKey :: KeepKey :: KeepKeyRows :: SameBucket :: SingleRow :: SingleListRow :: UnusedLet :: SomeId
    :: AndTrue :: IfConst :: ShareUpdates :: ShareLookups :: nil.

(* Each rule comes after the rules that produce its input, and before the more general rules matching the same term *)
Definition rule_order : list rule :=
  UniqUpdate :: UniqUpdateWhere :: MinCons :: MinWrite :: DictSnoc :: FoldCons
    :: RangeWrite :: NestWrite :: UniqDelete :: UniqCrossDelete :: UniqDeleteWhere :: DictDelete :: DictRemove :: DictUpdate
    :: ListDelete :: ListRemove :: TriDelete :: CountDelete :: CountKeyDelete :: CountSub :: GridRemove :: GridUpdate
    :: SwapFlatmapIf :: IfIntoFlatmap :: AnnotateCollection :: PushDownCollection :: TriLookup :: TriContains
    :: SetFilterBag :: NestLookup :: SplitAnd
    :: MinSkip :: CountLookup :: MinRead :: MinKey :: UniqLookup :: DictLookup :: ListLookup :: NestRange :: RangeLookup :: GridNear :: UniqScan
    :: UniqRead :: DictRead :: ListRead :: CountRead :: TriRead :: GridRead :: NestRead :: nil.

(* A program and the indexes chosen for each of its tables *)
Record anno_program := { program : scommand; indexes : list (string * list index_choice) }.

Definition passes_of (ap : anno_program) : list rule :=
  KeyRecord :: OrientEq
    :: List.flat_map (fun ti => List.flat_map (fun ic => match ic with
                                                         | MinIdx attr => MinSkipDelete (fst ti) attr :: nil
                                                         | _ => nil
                                                         end) (snd ti)) (indexes ap)
    ++ List.map (fun ti => CreateIdxs (fst ti) (snd ti)) (indexes ap) ++ rule_order.

Lemma tag_of_inj : Injective tag_of.
Proof.
  intros m n H. cbn in H. injection H as H.
  apply (f_equal NilEmpty.uint_of_string) in H. rewrite !NilEmpty.usu in H. injection H as H.
  rewrite <- (Unsigned.of_to m), <- (Unsigned.of_to n), H. reflexivity.
Qed.

Lemma map_fst_idxs_from : forall ics n, List.map fst (idxs_from n ics) = List.map tag_of (seq n (List.length ics)).
Proof.
  induction ics; intros; cbn; [ reflexivity | f_equal; apply IHics ].
Qed.

Lemma idxs_from_NoDup : forall ics, NoDup (List.map fst (idxs_from 0 ics)).
Proof.
  intros. rewrite map_fst_idxs_from. apply Injective_map_NoDup; [ exact tag_of_inj | apply seq_NoDup ].
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Definition run_passes (Gstore Genv : tenv) (ps : list (tenv -> tenv -> command -> command)) (c : command)
    : command :=
    fold_left (fun c f => f Gstore Genv c) ps c.

  Definition compile (Gstore Genv : tenv) (ipasses fpasses : list (tenv -> tenv -> command -> command))
    (sc : scommand) : result command :=
    match typecheck Gstore Genv (elab nil sc) with
    | Success c => Success (run_passes Gstore Genv fpasses (run_passes Gstore Genv ipasses c))
    | Failure err => Failure err
    end.

  Lemma run_passes_cons : forall Gstore Genv f ps c,
      run_passes Gstore Genv (f :: ps) c = run_passes Gstore Genv ps (f Gstore Genv c).
  Proof. reflexivity. Qed.

  Lemma run_inv_passes : forall (Gstore Genv : tenv) ps c,
      tenv_wf Gstore -> tenv_wf Genv ->
      Forall (pass_ictx_sound (locals := locals)) ps ->
      maintains_invs (locals := locals) Gstore Genv nil (fun _ _ => True) c ->
      maintains_invs (locals := locals) Gstore Genv nil (fun _ _ => True) (run_passes Gstore Genv ps c) /\
        forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
          interp_command store env (run_passes Gstore Genv ps c) = interp_command store env c.
  Proof.
    intros Gstore Genv ps; induction ps as [ | f ps IH ]; intros c H_Gs H_Ge H_ps H_c.
    1: split; [ exact H_c | reflexivity ].
    rewrite run_passes_cons. inversion H_ps as [ | ? ? H_f H_ps' ]; subst.
    destruct (H_f Gstore Genv nil _ c H_Gs H_Ge (Forall_nil _) H_c) as [ H_c' H_sem ].
    destruct (IH _ H_Gs H_Ge H_ps' H_c') as [ H_r H_rsem ].
    split; [ exact H_r | ].
    intros store env H_str H_env. rewrite H_rsem by assumption. apply H_sem; auto. constructor.
  Qed.

  Lemma run_wt_passes : forall (Gstore Genv : tenv) ps c,
      tenv_wf Gstore -> tenv_wf Genv ->
      Forall (pass_sound (locals := locals)) ps ->
      well_typed Gstore Genv c ->
      well_typed Gstore Genv (run_passes Gstore Genv ps c) /\
        forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
          interp_command store env (run_passes Gstore Genv ps c) = interp_command store env c.
  Proof.
    intros Gstore Genv ps; induction ps as [ | f ps IH ]; intros c H_Gs H_Ge H_ps H_c.
    1: split; [ exact H_c | reflexivity ].
    rewrite run_passes_cons. inversion H_ps as [ | ? ? H_f H_ps' ]; subst.
    destruct (H_f Gstore Genv c H_Gs H_Ge H_c) as [ H_c' H_sem ].
    destruct (IH _ H_Gs H_Ge H_ps' H_c') as [ H_r H_rsem ].
    split; [ exact H_r | ].
    intros store env H_str H_env. rewrite H_rsem by assumption. apply H_sem; assumption.
  Qed.

  Theorem compile_sound : forall (Gstore Genv : tenv) ipasses fpasses sc c,
      tenv_wf Gstore -> tenv_wf Genv ->
      Forall (pass_ictx_sound (locals := locals)) ipasses ->
      Forall (pass_sound (locals := locals)) fpasses ->
      compile Gstore Genv ipasses fpasses sc = Success c ->
      well_typed Gstore Genv c /\
        forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
          interp_command store env c = interp_command store env (elab nil sc).
  Proof.
    unfold compile; intros * H_Gs H_Ge H_ip H_fp H_c.
    destruct (typecheck Gstore Genv (elab nil sc)) as [ c0 | ] eqn:E; [ | discriminate ].
    injection H_c as <-.
    pose proof (elab_prog_maintains_invs (locals := locals) sc Gstore Genv c0 H_Gs H_Ge E) as H_m.
    destruct (run_inv_passes Gstore Genv ipasses c0 H_Gs H_Ge H_ip H_m) as [ H_m' H_isem ].
    destruct (run_wt_passes Gstore Genv fpasses _ H_Gs H_Ge H_fp (maintains_invs__well_typed _ _ _ _ _ H_m'))
      as [ H_wt H_fsem ].
    split; [ exact H_wt | ].
    intros store env H_str H_env. rewrite H_fsem, H_isem by assumption.
    exact (command_typechecker_preserve_sem _ _ _ _ E store env).
  Qed.

  Corollary erase_dead_field_at_sound : forall tbl fld,
      pass_sound (locals := locals)
        (fun Gstore _ c => at_letmut tbl (fun Gstore c => erase_dead_field fld Gstore Gstore c) Gstore c).
  Proof.
    intros. apply at_letmut_sound. exact (erase_dead_field_sound fld).
  Qed.

  Lemma idxs_from_ok : forall ics n, Forall (fun '(_, idx) => IndexInterface.ok idx) (idxs_from n ics).
  Proof.
    induction ics as [ | [ attr | attr | attr | attr | attr pk seps | ks | ax ay cs | a b | attr ] ics IH ]; intros; constructor; try apply IH.
    1: apply dict_idx_ok.
    1: apply list_idx_ok.
    1: apply dict_idx_ok.
    1: apply uniq_idx_ok.
    1: apply tri_idx_ok.
    1: apply count_idx_ok.
    1: apply grid_idx_ok.
    1: apply nest_idx_ok.
    1: apply min_idx_ok.
  Qed.

  Lemma idxs_from_holes : forall ics n, Forall (fun '(_, idx) => @hole idx = "_h") (idxs_from n ics).
  Proof.
    induction ics as [ | ic ics IH ]; intros; constructor; [ destruct ic; reflexivity | apply IH ].
  Qed.

  Definition create_at (tbl : string) (ics : list index_choice) (c : command) : command :=
    match c with
    | CLetMut _ x _ _ _ =>
        if String.eqb x tbl then create_idxs (idxs_from 0 ics) "_h" "tbl" "idx" c else c
    | _ => c
    end.

  Definition served_by_one (ictx : list invariant) (l : expr) (x : string) (p : expr) : bool :=
    dict_serves ictx l x p || range_serves ictx l x p || uniq_serves ictx l x p.

  (* Whether a stored index serves the rows of l satisfying p, which the write rules then read as a bag;
     for a conjunction, whether one serves its first conjunct, whose rows SplitAnd filters *)
  Definition rows_served (ictx : list invariant) (l : expr) (x : string) (p : expr) : bool :=
    served_by_one ictx l x p
    || match conj_of p with Some (p1, _) => served_by_one ictx l x p1 | None => false end.

  (* SplitAnd splits a filter of a table's rows when an index serves the first conjunct but not the whole *)
  Definition split_served (ictx : list invariant) (e : expr) : bool :=
    match split_and_of e with
    | Some (EUnop OBagOfList l, x, p1, q, _, _) =>
        served_by_one ictx l x p1 && negb (served_by_one ictx l x (EBinop OAnd p1 q))
    | _ => false
    end.

  Definition split_and_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if split_served ictx e then split_and_head e else e.

  Lemma split_and_rule_sound : expr_rule_ictx_sound (locals := locals) split_and_rule.
  Proof.
    apply (gated_expr_rule_ictx_sound (fun ictx _ e => split_served ictx e)). exact split_and_head_sound.
  Qed.

  Definition expr_rule_of (r : rule) : list invariant -> tenv -> expr -> expr :=
    match r with
    | AnnotateCollection => fun _ _ => annotate_collection
    | PushDownCollection => fun _ _ => push_down_collection
    | SetFilterBag => fun _ _ => set_filter_bag_head
    | KeyRecord => fun _ _ => key_record_head
    | OrientEq => fun _ _ => orient_eq_head
    | SwapFlatmapIf => fun _ _ => swap_flatmap_if_head
    | IfIntoFlatmap => fun _ _ => if_nil_into_flatmap_head
    | SplitAnd => split_and_rule
    | DictSnoc => fun _ _ => dict_snoc_head
    | FoldCons => fun _ _ => fold_cons_head
    | DictDelete => fun _ _ => dict_delete_head
    | DictRemove => fun ictx _ => dict_remove_head (rows_served ictx)
    | DictUpdate => fun ictx _ => dict_update_head (rows_served ictx)
    | DictLookup => dict_lookup_rule
    | DictRead => dict_read_rule
    | ListDelete => fun _ _ => list_delete_head
    | ListRemove => fun ictx _ => list_remove_head (rows_served ictx)
    | ListLookup => list_lookup_rule
    | ListRead => list_read_rule
    | RangeLookup => range_lookup_rule
    | RangeWrite => fun _ _ => range_write_head
    | MinKey => min_key_rule
    | UniqDelete => fun _ _ => uniq_delete_head
    | UniqCrossDelete => uniq_cross_delete_rule
    | UniqDeleteWhere => uniq_delete_where_rule rows_served
    | UniqLookup => uniq_lookup_rule
    | UniqRead => uniq_read_rule
    | TriLookup => tri_lookup_rule
    | TriContains => tri_contains_rule
    | TriDelete => tri_delete_rule
    | TriRead => tri_read_rule
    | UniqScan => uniq_scan_rule
    | CountLookup => count_lookup_rule
    | CountRead => count_read_rule
    | CountDelete => fun _ _ => count_delete_head
    | CountKeyDelete => count_key_delete_rule
    | CountSub => fun _ _ => count_sub_head
    | GridRemove => fun ictx _ => grid_remove_head (rows_served ictx)
    | GridUpdate => fun ictx _ => grid_update_head (rows_served ictx)
    | GridNear => grid_near_rule
    | GridRead => grid_read_rule
    | NestWrite => fun _ _ => nest_write_head
    | NestLookup => nest_lookup_rule
    | NestRange => nest_range_rule
    | NestRead => nest_read_rule
    | MinCons => fun _ _ => min_cons_head
    | MinWrite => min_write_rule
    | MinSkip => min_skip_rule
    | MinRead => min_read_rule
    | MinSkipDelete _ _ | CreateIdxs _ _ | UniqUpdate | UniqUpdateWhere => fun _ _ e => e
    end.

  Definition cmd_rule_of (r : rule) : list invariant -> tenv -> command -> command :=
    match r with
    | CreateIdxs tbl ics => fun _ _ => create_at tbl ics
    | MinSkipDelete tbl attr => fun _ _ => min_skip_delete tbl attr
    | UniqUpdate => assign_rule uniq_update_rule
    | UniqUpdateWhere => assign_rule (uniq_update_where_rule rows_served)
    | _ => fun _ _ c => c
    end.

  Definition pass_of (r : rule) : tenv -> tenv -> command -> command :=
    fun Gstore _ c => fold_command_with_ictx (expr_rule_of r) (cmd_rule_of r) nil Gstore c.

  (* Every program's checks are guarded first; a table without constraints leaves it the identity *)
  Definition guard_pass : tenv -> tenv -> command -> command :=
    fun Gstore _ c => fold_command_with_ictx guard_rule (fun _ _ c => c) nil Gstore c.

  Definition cleanup_expr_of (r : cleanup) : list invariant -> tenv -> expr -> expr :=
    match r with
    | ReuseLookup => fun _ _ => reuse_lookup_head
    | KeepProbedKey => keep_probed_key_rule
    | KeepKey => fun _ _ => keep_key_head
    | KeepKeyRows => fun _ _ => keep_key_rows_head
    | SameBucket => fun _ _ => same_bucket_head
    | SingleRow => fun _ _ => single_row_head
    | SingleListRow => fun _ _ => single_list_row_head
    | UnusedLet => fun _ _ => unused_let_head
    | SomeId => fun _ _ => some_id_head
    | AndTrue => fun _ _ => and_true_head
    | IfConst => fun _ _ e => e
    | ShareUpdates => fun _ _ => share_updates_head
    | ShareLookups => fun _ _ => share_lookups_head
    end.

  Definition cleanup_cmd_of (r : cleanup) : list invariant -> tenv -> command -> command :=
    match r with
    | IfConst => fun _ _ => if_const_head
    | _ => fun _ _ c => c
    end.

  Definition cleanup_pass (r : cleanup) : tenv -> tenv -> command -> command :=
    fun Gstore _ c => fold_command_with_ictx (cleanup_expr_of r) (cleanup_cmd_of r) nil Gstore c.

  Definition erase_pass (tf : string * string) : tenv -> tenv -> command -> command :=
    fun Gstore _ c => at_letmut (fst tf) (fun Gstore c => erase_dead_field (snd tf) Gstore Gstore c) Gstore c.

  Definition compile_anno (Gstore Genv : tenv) (ap : anno_program) : result command :=
    compile Gstore Genv (guard_pass :: List.map pass_of (passes_of ap) ++ List.map cleanup_pass cleanups)
      (List.map (fun ti => erase_pass (fst ti, "tbl")) (indexes ap)) (program ap).

  Lemma create_at_sound : forall tbl ics, pass_ictx_sound (locals := locals) (fun _ _ => create_at tbl ics).
  Proof.
    unfold pass_ictx_sound; intros * H_Gs H_Ge H_ictx H_m.
    destruct c; try (split; [ exact H_m | intros; reflexivity ]). cbn [create_at].
    destruct (String.eqb x tbl); [ | split; [ exact H_m | intros; reflexivity ] ].
    exact (create_idxs_sound _ (idxs_ok := idxs_from_ok ics 0) (idxs_from_NoDup ics) "_h" (idxs_from_holes ics 0)
             "tbl" "idx" ltac:(discriminate) Gstore Genv ictx path_cond _ H_Gs H_Ge H_ictx H_m).
  Qed.

  Lemma expr_rule_of_sound : forall r, expr_rule_ictx_sound (locals := locals) (expr_rule_of r).
  Proof.
    destruct r; cbn [expr_rule_of];
      try apply id_expr_rule_ictx_sound; try apply dict_lookup_rule_sound;
      try apply dict_read_rule_sound; try apply list_lookup_rule_sound; try apply list_read_rule_sound; try apply range_lookup_rule_sound; try apply min_key_rule_sound; try apply uniq_cross_delete_rule_sound; try apply uniq_delete_where_rule_sound;
      try (apply dep_expr_rule_ictx_sound; intros;
           first [ apply dict_remove_head_sound | apply dict_update_head_sound | apply list_remove_head_sound | apply grid_remove_head_sound | apply grid_update_head_sound ]);
      try apply uniq_lookup_rule_sound; try apply split_and_rule_sound;
      try apply uniq_read_rule_sound; try apply tri_lookup_rule_sound; try apply tri_contains_rule_sound; try apply uniq_scan_rule_sound; try apply count_lookup_rule_sound; try apply count_read_rule_sound;
      try apply count_key_delete_rule_sound; try apply grid_near_rule_sound; try apply grid_read_rule_sound; try apply tri_delete_rule_sound;
      try apply tri_read_rule_sound; try apply nest_lookup_rule_sound; try apply nest_range_rule_sound;
      try apply nest_read_rule_sound; try apply min_write_rule_sound; try apply min_skip_rule_sound; try apply min_read_rule_sound;
      apply expr_rule_sound__expr_rule_ictx_sound.
    1: apply annotate_collection_sound.
    1: apply push_down_collection_sound.
    1: apply set_filter_bag_head_sound.
    1: apply key_record_head_sound.
    1: apply orient_eq_head_sound.
    1: apply swap_flatmap_if_head_sound.
    1: apply if_nil_into_flatmap_head_sound.
    1: apply dict_snoc_head_sound.
    1: apply fold_cons_head_sound.
    1: apply dict_delete_head_sound.
    1: apply list_delete_head_sound.
    1: apply range_write_head_sound.
    1: apply uniq_delete_head_sound.
    1: apply count_delete_head_sound.
    1: apply count_sub_head_sound.
    1: apply nest_write_head_sound.
    1: apply min_cons_head_sound.
  Qed.

  Lemma cmd_rule_of_sound : forall r, cmd_rule_ictx_sound (locals := locals) (cmd_rule_of r).
  Proof.
    destruct r; cbn [cmd_rule_of]; try apply id_cmd_rule_ictx_sound.
    1: apply assign_rule_ictx_sound__cmd_rule_ictx_sound, uniq_update_rule_sound.
    1: apply assign_rule_ictx_sound__cmd_rule_ictx_sound, uniq_update_where_rule_sound.
    1: apply pass_ictx_sound__cmd_rule_ictx_sound, min_skip_delete_sound.
    1: apply pass_ictx_sound__cmd_rule_ictx_sound, create_at_sound.
  Qed.

  Lemma pass_of_sound : forall r, pass_ictx_sound (locals := locals) (pass_of r).
  Proof.
    intros. apply fold_command_with_ictx_sound; [ apply expr_rule_of_sound | apply cmd_rule_of_sound ].
  Qed.

  Lemma guard_pass_sound : pass_ictx_sound (locals := locals) guard_pass.
  Proof.
    apply fold_command_with_ictx_sound; [ apply guard_rule_sound | apply id_cmd_rule_ictx_sound ].
  Qed.

  Lemma cleanup_pass_sound : forall r, pass_ictx_sound (locals := locals) (cleanup_pass r).
  Proof.
    intros. apply fold_command_with_ictx_sound.
    1: destruct r; cbn [cleanup_expr_of]; try apply id_expr_rule_ictx_sound; try apply keep_probed_key_rule_sound;
       apply expr_rule_sound__expr_rule_ictx_sound.
    1: apply reuse_lookup_head_sound.
    1: apply keep_key_head_sound.
    1: apply keep_key_rows_head_sound.
    1: apply same_bucket_head_sound.
    1: apply single_row_head_sound.
    1: apply single_list_row_head_sound.
    1: apply unused_let_head_sound.
    1: apply some_id_head_sound.
    1: apply and_true_head_sound.
    1: apply share_updates_head_sound.
    1: apply share_lookups_head_sound.
    1: destruct r; cbn [cleanup_cmd_of]; try apply id_cmd_rule_ictx_sound.
       apply pass_ictx_sound__cmd_rule_ictx_sound, if_const_head_sound.
  Qed.

  Theorem compile_anno_sound : forall (Gstore Genv : tenv) ap c,
      tenv_wf Gstore -> tenv_wf Genv ->
      compile_anno Gstore Genv ap = Success c ->
      well_typed Gstore Genv c /\
        forall store env : locals, locals_wf Gstore store -> locals_wf Genv env ->
          interp_command store env c = interp_command store env (elab nil (program ap)).
  Proof.
    intros * H_Gs H_Ge H. eapply compile_sound; [ exact H_Gs | exact H_Ge | | | exact H ].
    1: constructor; [ apply guard_pass_sound | ];
       apply Forall_app; split; apply Forall_map, Forall_forall; intros; [ apply pass_of_sound | apply cleanup_pass_sound ].
    1: apply Forall_map, Forall_forall; intros; apply erase_dead_field_at_sound.
  Qed.
End WithMap.
