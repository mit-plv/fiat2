Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.StringFacts fiat2.FlatmapForms fiat2.KeyForms
  fiat2.index.IndexInterface fiat2.index.IndexUtils fiat2.index.UniqueIndex.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* A trigram index on a text attribute, as PostgreSQL's pg_trgm builds one:
   from each trigram of the words of the text, each word padded with two
   blanks in front and one behind, to the set of the keys of the rows whose
   text has it.  The rows themselves are read back through a unique index on
   the key. *)

Ltac get_var := repeat (rewrite map.get_put_diff by discriminate); apply map.get_put_same.

Definition pad_expr (w : expr) : expr :=
  EBinop OConcatString (EAtom (AString "  ")) (EBinop OConcatString w (EAtom (AString " "))).

Definition tri_body (attr pk seps : string) : expr :=
  EFold (EBinop OWords (EAtom (AString seps)) (EAccess (EVar "_tup") attr)) (EVar "_acc") "_w" "_wacc"
    (EFold (EUnop OTrigrams (pad_expr (EVar "_w"))) (EVar "_wacc") "_g" "_gacc"
       (ETernop OInsert (EVar "_gacc") (EVar "_g")
          (EBinop OSetInsert
             (EOptMatch (EBinop OLookup (EVar "_gacc") (EVar "_g")) (EAtom (AEmptySet None)) "_s" (EVar "_s"))
             (EAccess (EVar "_tup") pk)))).

Definition tri_fold (attr pk seps : string) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (tri_body attr pk seps).

(* The attribute, key, separators and rows of an index built from scratch *)
Definition tri_fold_of (e : expr) : option (string * string * string * expr) :=
  match e with
  | EFold l _ _ _
      (EFold (EBinop OWords (EAtom (AString seps)) (EAccess _ attr)) _ _ _
         (EFold _ _ _ _ (ETernop _ _ _ (EBinop OSetInsert _ (EAccess _ pk))))) =>
      if expr_eqb e (tri_fold attr pk seps l) then Some (attr, pk, seps, l) else None
  | _ => None
  end.

Definition row_grams (attr seps : string) (v : value) : list string :=
  match row_key attr v with
  | VString s => flat_map (fun w => trigrams (pad w)) (words seps s)
  | _ => nil
  end.

Definition gram_set (g : value) (d : list (value * value)) : list value :=
  match dict_lookup g d with
  | Some (VSet s) => s
  | _ => nil
  end.

Definition gram_insert (k : value) (g : string) (d : list (value * value)) : list (value * value) :=
  dict_insert (VString g) (VSet (set_insert k (gram_set (VString g) d))) d.

Definition tri_step (attr pk seps : string) (v : value) (d : list (value * value)) : list (value * value) :=
  fold_right (gram_insert (row_key pk v)) d (row_grams attr seps v).

Definition tri_of (attr pk seps : string) (rows : list value) : list (value * value) :=
  fold_right (tri_step attr pk seps) nil rows.

Definition has_gram (attr seps g : string) (v : value) : bool := inb String.eqb g (row_grams attr seps v).

Lemma tri_fold_of_spec : forall e attr pk seps l, tri_fold_of e = Some (attr, pk, seps, l) -> e = tri_fold attr pk seps l.
Proof.
  unfold tri_fold_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <-. apply expr_eqb_true. assumption.
Qed.

Lemma tri_fold_of_tri_fold : forall attr pk seps l, tri_fold_of (tri_fold attr pk seps l) = Some (attr, pk, seps, l).
Proof.
  intros. unfold tri_fold_of, tri_fold, tri_body, pad_expr. cbv beta iota. rewrite expr_eqb_refl. reflexivity.
Qed.

Lemma set_insert_idem : forall v (l : list value), set_insert v (set_insert v l) = set_insert v l.
Proof.
  assert (H_lt : forall v, value_ltb v v = false) by (intros; unfold value_ltb; rewrite value_compare_refl; reflexivity).
  induction l as [ | v' l IH ]; cbn [set_insert].
  1: rewrite H_lt, value_eqb_refl; reflexivity.
  destruct (value_ltb v v') eqn:E_lt.
  1: cbn [set_insert]; rewrite H_lt, value_eqb_refl; reflexivity.
  destruct (value_eqb v v') eqn:E_eq; [ cbn [set_insert]; rewrite E_lt, E_eq; reflexivity | ].
  cbn [set_insert]. rewrite E_lt, E_eq, IH. reflexivity.
Qed.

Lemma lookup_fold_gram_insert : forall k gs d kv,
    dict_wf d ->
    dict_lookup kv (fold_right (gram_insert k) d gs) =
      match kv with
      | VString g => if inb String.eqb g gs then Some (VSet (set_insert k (gram_set kv d))) else dict_lookup kv d
      | _ => dict_lookup kv d
      end.
Proof.
  induction gs as [ | g gs IH ]; intros d kv H_wf; cbn [fold_right inb].
  1: destruct kv; reflexivity.
  assert (H_wf' : dict_wf (fold_right (gram_insert k) d gs)).
  1:{ clear IH. induction gs; cbn [fold_right]; [ exact H_wf | apply dict_insert_preserve_dict_wf; assumption ]. }
  unfold gram_insert at 1. destruct (value_eqb kv (VString g)) eqn:E.
  1:{ apply value_eqb_eq in E; subst kv. rewrite dict_lookup_insert_same. rewrite String.eqb_refl.
      unfold gram_set at 1. rewrite IH by exact H_wf. destruct (inb String.eqb g gs).
      1: rewrite set_insert_idem; reflexivity.
      1: reflexivity. }
  1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E; discriminate).
      rewrite IH by exact H_wf. destruct kv; try reflexivity.
      destruct (String.eqb g s) eqn:E_g; [ apply String.eqb_eq in E_g; subst; rewrite value_eqb_refl in E; discriminate | ].
      reflexivity. }
Qed.

Lemma tri_of_wf : forall attr pk seps rows, dict_wf (tri_of attr pk seps rows).
Proof.
  induction rows as [ | v rows IH ]; cbn [tri_of fold_right]; [ exact I | ].
  unfold tri_step. generalize (row_grams attr seps v). intros gs.
  induction gs; cbn [fold_right]; [ exact IH | apply dict_insert_preserve_dict_wf; assumption ].
Qed.

Lemma filter_nil_of_existsb : forall A (f : A -> bool) l, existsb f l = false -> filter f l = nil.
Proof.
  induction l as [ | a l IH ]; cbn [existsb filter]; intros H; [ reflexivity | ].
  apply Bool.orb_false_iff in H as [ H1 H2 ]. rewrite H1. apply IH, H2.
Qed.

(* A trigram's bucket holds the keys of the rows having it *)
Lemma tri_of_lookup : forall attr pk seps rows kv,
    dict_lookup kv (tri_of attr pk seps rows) =
      match kv with
      | VString g =>
          if existsb (has_gram attr seps g) rows
          then Some (VSet (list_to_set (List.map (row_key pk) (filter (has_gram attr seps g) rows))))
          else None
      | _ => None
      end.
Proof.
  induction rows as [ | v rows IH ]; intros kv; cbn [tri_of fold_right].
  1: destruct kv; reflexivity.
  fold (tri_of attr pk seps rows). unfold tri_step.
  rewrite lookup_fold_gram_insert by apply tri_of_wf.
  destruct kv; try apply IH.
  cbn [existsb filter]. unfold has_gram at 1 3.
  destruct (inb String.eqb s (row_grams attr seps v)) eqn:E; cbn [orb].
  1:{ unfold gram_set. rewrite IH. cbn [List.map list_to_set fold_right].
      destruct (existsb (has_gram attr seps s) rows) eqn:E_ex; [ reflexivity | ].
      rewrite (filter_nil_of_existsb _ _ _ E_ex). reflexivity. }
  1: exact (IH (VString s)).
Qed.

Definition tri_ty (kt : type) : type := TDict Unranged TString (TSet kt).

Definition tri_idx_ty (pk : string) (t : type) : type :=
  match t with
  | TList (TRecord rt) => tri_ty (get_attr_type rt pk)
  | _ => TUnit
  end.

Definition tbl_has_text (attr pk : string) (t : type) : bool :=
  match t with
  | TList (TRecord rt) => type_eqb (get_attr_type rt attr) TString && inb String.eqb attr (List.map fst rt)
                          && inb String.eqb pk (List.map fst rt)
  | _ => false
  end.

Definition tri_idx (attr pk seps : string) : IndexInterface.index :=
  IndexInterface.mk "_h" (tri_fold attr pk seps (EVar "_h")) (tri_idx_ty pk) (tbl_has_text attr pk).

Definition tri_aux_of (attr pk seps : string) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      if expr_eqb ti (tri_fold attr pk seps (EVar h)) && expr_eqb l (access_path (ELoc tbl) id_path)
      then Some (access_path (ELoc tbl) aux_path) else None
  | _ => None
  end.

(* The stored trigram index of the rows l, if the context has one *)
Fixpoint tri_aux (ictx : list invariant) (attr pk seps : string) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match tri_aux_of attr pk seps l i with
                 | Some aux => Some aux
                 | None => tri_aux ictx attr pk seps l
                 end
  end.

Definition tri_read_head (ictx : list invariant) (e : expr) : expr :=
  match tri_fold_of e with
  | Some (attr, pk, seps, l) => match tri_aux ictx attr pk seps l with
                                | Some aux => aux
                                | None => e
                                end
  | None => e
  end.

Lemma tri_aux_spec : forall ictx attr pk seps l aux,
    tri_aux ictx attr pk seps l = Some aux ->
    exists tbl id_path aux_path h,
      In (IndexInv tbl id_path aux_path h (tri_fold attr pk seps (EVar h))) ictx /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [tri_aux]; intros * H; [ discriminate | ].
  destruct (tri_aux_of attr pk seps l i) eqn:E.
  1:{ injection H as <-. unfold tri_aux_of in E. destruct i; try discriminate.
      destruct (_ && _) eqn:E'; [ | discriminate ]. injection E as <-.
      apply Bool.andb_true_iff in E' as [ E1 E2 ]. apply expr_eqb_true in E1, E2. subst.
      do 4 eexists; split; [ left; reflexivity | auto ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & H_in & H_rest).
      do 4 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Definition buckets_sets (d : list (value * value)) : Prop := forall k b, dict_lookup k d = Some b -> exists l, b = VSet l.

Lemma gram_insert_sets : forall k gs d, buckets_sets d -> buckets_sets (fold_right (gram_insert k) d gs).
Proof.
  induction gs as [ | g gs IH ]; intros d H; cbn [fold_right]; [ exact H | ].
  intros k' b E. unfold gram_insert in E. destruct (value_eqb k' (VString g)) eqn:E_k.
  1: apply value_eqb_eq in E_k; subst; rewrite dict_lookup_insert_same in E; injection E as <-; eauto.
  1: rewrite dict_lookup_insert_diff in E by (intros ->; rewrite value_eqb_refl in E_k; discriminate); eapply IH; eauto.
Qed.

Lemma tri_of_sets : forall attr pk seps rows, buckets_sets (tri_of attr pk seps rows).
Proof.
  intros * k b E. rewrite tri_of_lookup in E. destruct k; try discriminate.
  destruct (existsb _ _); [ injection E as <-; eauto | discriminate ].
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_pad : forall (store env : locals) w s,
      interp_expr store env w = VString s -> interp_expr store env (pad_expr w) = VString (pad s).
  Proof.
    intros * H. cbn [pad_expr interp_expr interp_atom interp_binop]. rewrite H. reflexivity.
  Qed.

  Lemma interp_gram_fold : forall (pk : string) (store env : locals) v gs d,
      map.get env "_tup" = Some v -> buckets_sets d ->
      fold_right (fun g a => interp_expr store (map.put (map.put env "_g" g) "_gacc" a)
                               (ETernop OInsert (EVar "_gacc") (EVar "_g")
                                  (EBinop OSetInsert
                                     (EOptMatch (EBinop OLookup (EVar "_gacc") (EVar "_g")) (EAtom (AEmptySet None)) "_s" (EVar "_s"))
                                     (EAccess (EVar "_tup") pk))))
        (VDict d) (List.map VString gs)
      = VDict (fold_right (gram_insert (row_key pk v)) d gs).
  Proof.
    intros * H_v H_d. induction gs as [ | g gs IH ]; cbn [List.map fold_right]; [ reflexivity | ].
    rewrite IH. cbn [interp_expr]. unfold get_local.
    rewrite !map.get_put_same, map.get_put_diff, map.get_put_same by discriminate.
    cbn [interp_binop interp_ternop interp_atom].
    pose proof (gram_insert_sets (row_key pk v) gs d H_d (VString g)) as H_s.
    unfold gram_insert, gram_set. destruct (dict_lookup (VString g) _) as [ b | ] eqn:E.
    1:{ destruct (H_s b eq_refl) as [ l -> ]. rewrite map.get_put_same.
        rewrite !map.get_put_diff by discriminate. rewrite H_v. reflexivity. }
    1: rewrite !map.get_put_diff by discriminate; rewrite H_v; reflexivity.
  Qed.

  Definition gram_body (pk : string) : expr :=
    ETernop OInsert (EVar "_gacc") (EVar "_g")
      (EBinop OSetInsert
         (EOptMatch (EBinop OLookup (EVar "_gacc") (EVar "_g")) (EAtom (AEmptySet None)) "_s" (EVar "_s"))
         (EAccess (EVar "_tup") pk)).

  Lemma interp_word_fold : forall pk (store env : locals) v ws d,
      map.get env "_tup" = Some v -> buckets_sets d ->
      fold_right (fun w a => interp_expr store (map.put (map.put env "_w" w) "_wacc" a)
                               (EFold (EUnop OTrigrams (pad_expr (EVar "_w"))) (EVar "_wacc") "_g" "_gacc" (gram_body pk)))
        (VDict d) (List.map VString ws)
      = VDict (fold_right (gram_insert (row_key pk v)) d (flat_map (fun w => trigrams (pad w)) ws)).
  Proof.
    intros * H_v H_d. induction ws as [ | w ws IH ]; cbn [List.map fold_right flat_map]; [ reflexivity | ].
    rewrite IH, interp_EFold.
    change (interp_expr store ?en (EUnop OTrigrams ?e)) with (interp_unop OTrigrams (interp_expr store en e)).
    rewrite (interp_pad _ _ (EVar "_w") w) by (cbn [interp_expr]; unfold get_local;
                                              rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    cbn [interp_unop]. change (interp_expr store ?en (EVar "_wacc")) with (get_local en "_wacc").
    unfold get_local at 1. rewrite map.get_put_same. rewrite fold_right_app.
    apply (interp_gram_fold pk store _ v).
    1: rewrite !map.get_put_diff by discriminate; exact H_v.
    1: apply gram_insert_sets; exact H_d.
  Qed.

  Lemma interp_tri_body : forall attr pk seps (store env : locals) v s d,
      map.get env "_tup" = Some v -> map.get env "_acc" = Some (VDict d) -> row_key attr v = VString s ->
      buckets_sets d ->
      interp_expr store env (tri_body attr pk seps) = VDict (tri_step attr pk seps v d).
  Proof.
    intros * H_v H_a H_s H_d. unfold tri_body, tri_step, row_grams. rewrite H_s, interp_EFold.
    replace (interp_expr store env (EBinop OWords (EAtom (AString seps)) (EAccess (EVar "_tup") attr)))
      with (VList (List.map VString (words seps s))).
    2:{ cbn [interp_expr interp_atom]. unfold get_local. rewrite H_v.
        change (match v with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr v).
        rewrite H_s. reflexivity. }
    change (interp_expr store env (EVar "_acc")) with (get_local env "_acc"). unfold get_local at 1. rewrite H_a.
    apply interp_word_fold; assumption.
  Qed.
End WithMap.

Section WithMap2.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_tri_fold : forall attr pk seps (store env : locals) l rows,
      interp_expr store env l = VList rows -> Forall (fun v => exists s, row_key attr v = VString s) rows ->
      interp_expr store env (tri_fold attr pk seps l) = VDict (tri_of attr pk seps rows).
  Proof.
    intros * E H. unfold tri_fold. rewrite interp_EFold, E. clear E.
    induction H as [ | v rows [ s H_s ] H IH ]; cbn [fold_right]; [ reflexivity | ].
    rewrite IH. apply (interp_tri_body _ _ _ _ _ _ s).
    1: rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity.
    1: apply map.get_put_same.
    1: exact H_s.
    1: apply tri_of_sets.
  Qed.

  Lemma row_key_typed : forall v rt a t,
      type_wf (TRecord rt) -> type_of_value v (TRecord rt) -> access_record rt a = Success t ->
      type_of_value (row_key a v) t.
  Proof.
    intros * H_wf H_v H_a.
    assert (H_ty : type_of (map.empty : tenv) (map.put map.empty "_v" (TRecord rt)) (EAccess (EVar "_v") a) t)
      by (econstructor; [ constructor; apply map.get_put_same | exact H_a ]).
    pose proof (type_sound _ _ _ _ H_ty tenv_wf_empty (tenv_wf_step _ _ tenv_wf_empty H_wf "_v")
                  (map.empty : locals) (map.put map.empty "_v" v) (locals_wf_empty _)
                  (locals_wf_step _ _ (locals_wf_empty _) "_v" _ _ H_v)) as H.
    cbn [interp_expr] in H. unfold get_local in H. rewrite map.get_put_same in H. exact H.
  Qed.

  Lemma typed_rows_text : forall rows rt attr,
      type_wf (TRecord rt) -> Forall (fun v => type_of_value v (TRecord rt)) rows -> access_record rt attr = Success TString ->
      Forall (fun v => exists s, row_key attr v = VString s) rows.
  Proof.
    intros * H_wf H H_a. eapply Forall_impl; [ | exact H ]. intros v H_v.
    pose proof (row_key_typed _ _ _ _ H_wf H_v H_a) as H_t. inversion H_t. eauto.
  Qed.


  Lemma tri_fold_ty : forall (Gstore Genv : tenv) attr pk seps l rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success TString -> access_record rt pk = Success kt ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore Genv (tri_fold attr pk seps l) (tri_ty kt).
  Proof.
    intros * H_wf H_a H_pk H_l. unfold tri_fold, tri_body, pad_expr, tri_ty.
    pose proof (access_record_ty_wf _ _ _ H_wf H_pk) as H_kt.
    apply TyEFold with (t1 := TRecord rt); [ exact H_l | repeat constructor; assumption | ].
    apply TyEFold with (t1 := TString).
    1: apply TyEBinop with (t1 := TString) (t2 := TString);
         [ constructor | repeat constructor | econstructor; [ constructor; get_var | exact H_a ] ].
    1: constructor; get_var.
    apply TyEFold with (t1 := TString).
    1:{ apply TyEUnop with (t1 := TString); [ constructor | ].
        apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | repeat constructor | ].
        apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | constructor; get_var | repeat constructor ]. }
    1: constructor; get_var.
    apply TyETernop with (t1 := TDict Unranged TString (TSet kt)) (t2 := TString) (t3 := TSet kt);
      [ constructor | constructor; get_var | constructor; get_var | ].
    apply TyEBinop with (t1 := TSet kt) (t2 := kt); [ constructor | | econstructor; [ constructor; get_var | exact H_pk ] ].
    apply TyEOptMatch with (t1 := TSet kt).
    1: apply TyEBinop with (t1 := TDict Unranged TString (TSet kt)) (t2 := TString);
         [ constructor | constructor; get_var | constructor; get_var ].
    1: repeat constructor; assumption.
    1: constructor; get_var.
  Qed.

  Lemma tbl_has_text_spec : forall attr pk t,
      tbl_has_text attr pk t = true ->
      exists rt, t = TList (TRecord rt) /\ access_record rt attr = Success TString /\
                   access_record rt pk = Success (get_attr_type rt pk).
  Proof.
    unfold tbl_has_text; intros * H.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    apply Bool.andb_true_iff in H as [ H H_pk ]. apply Bool.andb_true_iff in H as [ H_t H_a ].
    apply type_eqb_eq in H_t. apply inb_true_iff in H_a, H_pk.
    apply In_access_record in H_a as [ ta E_a ]. apply In_access_record in H_pk as [ tp E_p ].
    exists rt. split; [ reflexivity | ].
    unfold get_attr_type in *. rewrite E_a in H_t. subst. rewrite E_p. auto.
  Qed.

  #[global] Instance tri_idx_ok (attr pk seps : string) : ok (tri_idx attr pk seps).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty tri_idx].
    intros t H_wf H_is. apply tbl_has_text_spec in H_is as (rt & -> & H_a & H_pk).
    inversion H_wf; subst. cbn [tri_idx_ty].
    apply tri_fold_ty with (rt := rt); auto. constructor. apply map.get_put_same.
  Qed.

  Lemma tri_fold_ty_inv : forall (Gstore Genv : tenv) attr pk seps l t,
      type_of Gstore Genv (tri_fold attr pk seps l) t ->
      exists rt kt, type_of Gstore Genv l (TList (TRecord rt)) /\ access_record rt attr = Success TString /\
                      access_record rt pk = Success kt /\ t = tri_ty kt.
  Proof.
    intros * H. unfold tri_fold, tri_body, pad_expr in H. inversion H; subst.
    repeat lazymatch goal with
      | H : type_of _ _ (EFold _ _ _ _ _) _ |- _ => inversion H; subst; clear H
      end.
    inv_tys.
    all: do 2 eexists; split; [ eassumption | split; [ eassumption | split; [ eassumption | reflexivity ] ] ].
  Qed.

  Lemma tri_aux_correct : forall (Gstore Genv : tenv) ictx attr pk seps l aux t,
      Forall (inv_wf Gstore) ictx -> tri_aux ictx attr pk seps l = Some aux ->
      type_of Gstore Genv (tri_fold attr pk seps l) t ->
      type_of Gstore Genv aux t /\
        forall (store env : locals), tenv_wf Gstore -> tenv_wf Genv -> locals_wf Gstore store -> locals_wf Genv env ->
                                     holds_all store ictx ->
                                     interp_expr store env aux = interp_expr store env (tri_fold attr pk seps l).
  Proof.
    intros * H_ictx H_aux H_e.
    apply tri_aux_spec in H_aux as (tbl & id_path & aux_path & h & H_in & -> & ->).
    destruct (tri_fold_ty_inv _ _ _ _ _ _ _ H_e) as (rt & kt & H_l & H_a & H_pk & ->).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (tri_fold_ty_inv _ _ _ _ _ _ _ H_t) as (rt' & kt' & H_h & H_a' & H_pk' & ->).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => inversion H; subst; clear H end.
        rewrite H_pk in H_pk'. injection H_pk' as <-. exact H_aux. }
    1:{ intros store env H_Gs H_Ge H_str H_env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)).
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
        destruct (interp_expr store env (access_path (ELoc tbl) id_path)) as [ | | | | rows | | | | | ] eqn:E;
          inversion H_v; subst.
        pose proof (typed_rows_text rows rt attr ltac:(assumption) ltac:(assumption) H_a) as H_rows.
        rewrite (interp_tri_fold _ _ _ _ _ _ _ E H_rows).
        apply interp_tri_fold; [ | exact H_rows ].
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition tri_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := tri_read_head ictx.

  Theorem tri_read_rule_sound : expr_rule_ictx_sound (locals := locals) tri_read_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, tri_read_rule, tri_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (tri_fold_of e) as [ [ [ [ attr pk ] seps ] l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (tri_aux ictx attr pk seps l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        apply tri_fold_of_spec in E_f; subst.
        eapply tri_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (tri_fold_of e) as [ [ [ [ attr pk ] seps ] l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (tri_aux ictx attr pk seps l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        apply tri_fold_of_spec in E_f; subst.
        eapply tri_aux_correct in E_aux as [ _ H_aux ]; [ | eassumption .. ].
        apply H_aux; assumption. }
  Qed.
End WithMap2.

(* The source's fuzzy test on row r, pg_trgm's word similarity: some word of
   the text and the query q share at least tn/td of the trigrams of either,
   cross-multiplied, the query's trigram set and its size bound first *)
Definition sim_cond (r attr seps : string) (q : expr) (tn td : Z) (qs qn w f ws sh : string) : expr :=
  ELet (EUnop OSetOfList (EUnop OTrigrams (pad_expr q))) qs
    (ELet (EUnop OSetSize (EVar qs)) qn
       (EFold (EBinop OWords (EAtom (AString seps)) (EAccess (EVar r) attr)) (EAtom (ABool false)) w f
          (EBinop OOr (EVar f)
             (ELet (EUnop OSetOfList (EUnop OTrigrams (pad_expr (EVar w)))) ws
                (ELet (EUnop OSetSize (EBinop OSetIntersect (EVar qs) (EVar ws))) sh
                   (EUnop ONot
                      (EBinop OLess (EBinop OTimes (EVar sh) (EAtom (AInt td)))
                         (EBinop OTimes (EAtom (AInt tn))
                            (EBinop OMinus (EBinop OPlus (EVar qn) (EUnop OSetSize (EVar ws))) (EVar sh)))))))))).

Definition sim_of (r : string) (p : expr) : option (string * string * expr * Z * Z) :=
  match p with
  | ELet (EUnop OSetOfList (EUnop OTrigrams (EBinop OConcatString _ (EBinop OConcatString q _)))) qs
      (ELet _ qn
         (EFold (EBinop OWords (EAtom (AString seps)) (EAccess _ attr)) _ w f
            (EBinop OOr _
               (ELet _ ws
                  (ELet _ sh
                     (EUnop ONot (EBinop OLess (EBinop OTimes _ (EAtom (AInt td)))
                                    (EBinop OTimes (EAtom (AInt tn)) _)))))))) =>
      if expr_eqb p (sim_cond r attr seps q tn td qs qn w f ws sh) && names_nodup [r; qs; qn; w; f; ws; sh]
         && negb (free_immut_in r q) && Z.ltb 0 tn
      then Some (attr, seps, q, tn, td) else None
  | _ => None
  end.

Lemma sim_of_spec : forall r p attr seps q tn td,
    sim_of r p = Some (attr, seps, q, tn, td) ->
    exists qs qn w f ws sh,
      p = sim_cond r attr seps q tn td qs qn w f ws sh /\ NoDup [r; qs; qn; w; f; ws; sh] /\
        free_immut_in r q = false /\ (0 < tn)%Z.
Proof.
  unfold sim_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <-.
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H end.
  lazymatch goal with H : names_nodup _ = true |- _ => apply names_nodup_NoDup in H end.
  lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
  lazymatch goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end.
  do 6 eexists. eauto.
Qed.

Lemma set_insert_not_nil : forall v (l : list value), set_insert v l <> nil.
Proof.
  intros v [ | v' l ]; cbn [set_insert]; [ discriminate | ].
  destruct (value_ltb v v'); [ discriminate | ]. destruct (value_eqb v v'); discriminate.
Qed.

Lemma or_fold_true : forall (h : value -> value -> value) xs,
    fold_right (fun x a => apply_bool_binop orb a (h x a)) (VBool false) xs = VBool true ->
    exists x a, In x xs /\ h x a = VBool true.
Proof.
  induction xs as [ | x xs IH ]; cbn [fold_right]; intros H; [ discriminate | ].
  case_eq (fold_right (fun x a => apply_bool_binop orb a (h x a)) (VBool false) xs); intros * E_A; rewrite E_A in H;
    unfold apply_bool_binop in H; try discriminate.
  destruct (h x (VBool b)) eqn:E_h; try discriminate. injection H as H.
  destruct b.
  1: destruct (IH E_A) as (x' & a & H_in & H_h); exists x', a; split; [ right; exact H_in | exact H_h ].
  1: cbn [orb] in H; subst; exists x, (VBool false); split; [ left; reflexivity | exact E_h ].
Qed.

Section WithMap3.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Ltac nd := lazymatch goal with
             | H : NoDup _ |- ?a <> ?b =>
                 let E := fresh in intro E; subst; repeat (inversion H as [ | ? ? ? H' ]; subst; clear H; rename H' into H);
                 cbn [In] in *; intuition fail
             end.

  Lemma sim_cond_shared : forall (store env : locals) r attr seps q tn td qs qn w f ws sh v s qv,
      NoDup [r; qs; qn; w; f; ws; sh] -> free_immut_in r q = false -> (0 < tn)%Z ->
      interp_expr store env q = VString qv -> row_key attr v = VString s ->
      interp_expr store (map.put env r v) (sim_cond r attr seps q tn td qs qn w f ws sh) = VBool true ->
      exists wd, In wd (words seps s) /\
                   (tn * Z.of_nat (List.length (list_to_set (List.map VString (trigrams (pad qv))))) <=
                      Z.of_nat (List.length (filter (fun y => set_mem y (list_to_set (List.map VString (trigrams (pad wd)))))
                                               (list_to_set (List.map VString (trigrams (pad qv)))))) * td)%Z.
  Proof.
    intros * H_nd H_free H_tn E_q E_s H. unfold sim_cond in H.
    repeat lazymatch goal with Hn : NoDup (_ :: _) |- _ => inversion Hn; subst; clear Hn end.
    cbn [In] in *. repeat match goal with Hn : ~ (_ \/ _) |- _ => apply Decidable.not_or in Hn as [ ? ? ] end.
    set (QS := list_to_set (List.map VString (trigrams (pad qv)))).
    assert (E_A : interp_expr store (map.put env r v) (EUnop OSetOfList (EUnop OTrigrams (pad_expr q))) = VSet QS).
    1:{ cbn [interp_expr]. rewrite (interp_pad _ _ q qv); [ reflexivity | ].
        rewrite <- not_free_immut_put_sem by exact H_free. exact E_q. }
    change (interp_expr store ?E (ELet ?a ?x ?b)) with (interp_expr store (map.put E x (interp_expr store E a)) b) in H.
    rewrite E_A in H.
    change (interp_expr store ?E (ELet ?a ?x ?b)) with (interp_expr store (map.put E x (interp_expr store E a)) b) in H.
    replace (interp_expr store (map.put (map.put env r v) qs (VSet QS)) (EUnop OSetSize (EVar qs)))
      with (VInt (Z.of_nat (List.length QS))) in H by (cbn [interp_expr interp_unop]; unfold get_local; rewrite map.get_put_same; reflexivity).
    rewrite interp_EFold in H.
    replace (interp_expr store _ (EBinop OWords (EAtom (AString seps)) (EAccess (EVar r) attr)))
      with (VList (List.map VString (words seps s))) in H.
    2:{ cbn [interp_expr interp_atom]. unfold get_local. rewrite !map.get_put_diff, map.get_put_same by congruence.
        change (match v with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr v).
        rewrite E_s. reflexivity. }
    set (E2 := map.put (map.put (map.put env r v) qs (VSet QS)) qn (VInt (Z.of_nat (List.length QS)))) in H.
    erewrite fold_right_ext in H.
    2:{ intros x a. cbn [interp_expr interp_binop interp_atom]. unfold get_local at 1. rewrite map.get_put_same. reflexivity. }
    change (interp_expr store E2 (EAtom (ABool false))) with (VBool false) in H.
    apply or_fold_true in H as (x & a & H_in & H_x).
    apply in_map_iff in H_in as (wd & <- & H_wd).
    set (WS := list_to_set (List.map VString (trigrams (pad wd)))).
    cbn [interp_expr interp_unop interp_binop interp_atom] in H_x. unfold get_local, E2 in H_x.
    repeat first [ rewrite map.get_put_same in H_x | rewrite map.get_put_diff in H_x by congruence ].
    rewrite (interp_pad _ _ (EVar w) wd) in H_x
      by (cbn [interp_expr]; unfold get_local; rewrite map.get_put_diff, map.get_put_same by congruence; reflexivity).
    cbn [interp_binop apply_int_binop interp_unop] in H_x. fold WS in H_x.
    set (SH := filter (fun y => set_mem y WS) QS) in H_x.
    exists wd. split; [ exact H_wd | ].
    assert (H_le : (List.length SH <= List.length WS)%nat).
    1:{ apply NoDup_incl_length; [ apply NoDup_filter, list_to_set_NoDup | ].
        intros y H_y. apply filter_In in H_y as [ _ H_y ]. apply existsb_exists in H_y as (z & H_z & E_z).
        apply value_eqb_eq in E_z. subst. exact H_z. }
    injection H_x as H_x. apply Bool.negb_true_iff, Z.ltb_ge in H_x. fold WS SH. nia.
  Qed.
End WithMap3.

(* Each key in the buckets of the trigrams qs, with the number of those buckets it is in *)
Definition count_keys : expr :=
  EFold (ESort LikeSet (EVar "_s")) (EVar "_c") "_k" "_d"
    (ETernop OInsert (EVar "_d") (EVar "_k")
       (ERecord [("k", EVar "_k");
                 ("n", EBinop OPlus
                         (EOptMatch (EBinop OLookup (EVar "_d") (EVar "_k")) (EAtom (AInt 0)) "_m" (EAccess (EVar "_m") "n"))
                         (EAtom (AInt 1)))])).

(* The type of the counts of the keys pk of rows of type t, when t is known *)
Definition counts_ann (pk : string) (t : option type) : option (type * type) :=
  match t with
  | Some (TRecord rt) =>
      match access_record rt pk with Success kt => Some (kt, TRecord [("k", kt); ("n", TInt)]) | Failure _ => None end
  | _ => None
  end.

Definition counts (qs tri : expr) (ann : option (type * type)) : expr :=
  EFold (ESort LikeSet qs) (EAtom (AEmptyDict Unranged ann)) "_g" "_c"
    (EOptMatch (EBinop OLookup tri (EVar "_g")) (EVar "_c") "_s" count_keys).

Definition tri_filter_of (e : expr) : option (expr * string * expr) :=
  match e with
  | flatmap_filter_set (EUnop OSetOfList l) r p r' _ _ => if String.eqb r r' then Some (l, r, p) else None
  | _ => None
  end.

Definition row_ann (e : expr) : option type :=
  match e with flatmap_filter_set _ _ _ _ t _ => t | _ => None end.

(* The rows of the keys in at least tn/td of the buckets of the trigrams grams, each rechecked *)
Definition tri_probe (grams : expr) (attr pk seps : string) (l : expr) (tn td : Z) (r : string) (p : expr)
  (t : option type) : expr :=
  ELet (EUnop OSetOfList grams) "_qs"
    (EFlatmap LikeSet (EUnop OSetOfBag (EUnop ODictValues (counts (EVar "_qs") (tri_fold attr pk seps l) (counts_ann pk t))))
       "_e"
       (EIf (EUnop ONot (EBinop OLess (EBinop OTimes (EAccess (EVar "_e") "n") (EAtom (AInt td)))
                           (EBinop OTimes (EAtom (AInt tn)) (EUnop OSetSize (EVar "_qs")))))
          (EOptMatch (EBinop OLookup (uniq_fold [pk] l) (EAccess (EVar "_e") "k")) (EAtom (AEmptySet None)) r
             (EIf p (EBinop OSetInsert (EAtom (AEmptySet None)) (EVar r)) (EAtom (AEmptySet None))))
          (EAtom (AEmptySet None)))).

Definition tri_lookup_head (pk : string) (e : expr) : expr :=
  match tri_filter_of e with
  | Some (l, r, p) =>
      match sim_of r p with
      | Some (attr, seps, q, tn, td) => tri_probe (EUnop OTrigrams (pad_expr q)) attr pk seps l tn td r p (row_ann e)
      | None => e
      end
  | None => e
  end.

Definition tri_key_of (attr seps : string) (l : expr) (i : invariant) : option string :=
  match i with
  | IndexInv tbl id_path _ h ti =>
      match tri_fold_of ti with
      | Some (attr', pk, seps', EVar h') =>
          if String.eqb attr attr' && String.eqb seps seps' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some pk else None
      | _ => None
      end
  | _ => None
  end.

(* The key of a stored trigram index on attr of the rows l *)
Fixpoint tri_key (ictx : list invariant) (attr seps : string) (l : expr) : option string :=
  match ictx with
  | nil => None
  | i :: ictx => match tri_key_of attr seps l i with
                 | Some pk => Some pk
                 | None => tri_key ictx attr seps l
                 end
  end.

Definition tri_lookup_pk (ictx : list invariant) (e : expr) : option string :=
  match tri_filter_of e with
  | Some (l, r, p) =>
      match sim_of r p with
      | Some (attr, seps, q, _, _) =>
          match tri_key ictx attr seps l with
          | Some pk =>
              if has_key ictx [pk] l && negb (String.eqb r "_e") && negb (String.eqb r "_qs")
                 && negb (free_immut_in "_e" p) && negb (free_immut_in "_qs" p)
                 && forallb (fun x => negb (free_immut_in x l)) ["_qs"; "_g"; "_c"; "_e"]
              then Some pk else None
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition contains_of (r : string) (p : expr) : option (string * expr) :=
  match p with
  | EBinop OStrContains (EAccess (EVar r') attr) q =>
      if String.eqb r r' && negb (free_immut_in r q) then Some (attr, q) else None
  | _ => None
  end.

Definition tri_index_of (attr : string) (l : expr) (i : invariant) : option (string * string) :=
  match i with
  | IndexInv tbl id_path _ h ti =>
      match tri_fold_of ti with
      | Some (attr', pk, seps, EVar h') =>
          if String.eqb attr attr' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (pk, seps) else None
      | _ => None
      end
  | _ => None
  end.

(* The key and separators of a stored trigram index on attr of the rows l *)
Fixpoint tri_index (ictx : list invariant) (attr : string) (l : expr) : option (string * string) :=
  match ictx with
  | nil => None
  | i :: ictx => match tri_index_of attr l i with
                 | Some r => Some r
                 | None => tri_index ictx attr l
                 end
  end.

(* A pattern with a trigram and no separator in it lies inside one word of a text that contains it *)
Definition substr_guard (seps : string) (q : expr) : expr :=
  EBinop OAnd (EBinop OLess (EAtom (AInt 0)) (EUnop OSetSize (EUnop OSetOfList (EUnop OTrigrams q))))
    (EBinop OEq (EBinop OWords (EAtom (AString seps)) q) (EBinop OCons q (EAtom (ANil None)))).

(* A substring filter answered by the rows of the keys in the buckets of all the pattern's trigrams, each
   rechecked, when the pattern has a trigram and no separator, and by the filter otherwise *)
Definition tri_contains_head (pk seps : string) (e : expr) : expr :=
  match tri_filter_of e with
  | Some (l, r, p) =>
      match contains_of r p with
      | Some (attr, q) => EIf (substr_guard seps q) (tri_probe (EUnop OTrigrams q) attr pk seps l 1 1 r p (row_ann e)) e
      | None => e
      end
  | None => e
  end.

Definition tri_contains_pk (ictx : list invariant) (e : expr) : option (string * string) :=
  match tri_filter_of e with
  | Some (l, r, p) =>
      match contains_of r p with
      | Some (attr, _) =>
          match tri_index ictx attr l with
          | Some (pk, seps) =>
              if has_key ictx [pk] l && negb (String.eqb r "_e") && negb (String.eqb r "_qs")
                 && negb (free_immut_in "_e" p) && negb (free_immut_in "_qs" p)
                 && forallb (fun x => negb (free_immut_in x l)) ["_qs"; "_g"; "_c"; "_e"]
              then Some (pk, seps) else None
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition count_rec (k n : value) : value := VRecord [("k", k); ("n", n)].

Definition bump (k : value) (c : list (value * value)) : list (value * value) :=
  dict_insert k (count_rec k (apply_int_binop Z.add
                                (match dict_lookup k c with
                                 | Some (VRecord r) => record_proj "n" r
                                 | Some _ => VUnit
                                 | None => VInt 0
                                 end) (VInt 1))) c.

Definition counts_val (d : list (value * value)) (gs : list value) : list (value * value) :=
  fold_right (fun g c => match dict_lookup g d with
                         | Some (VSet s) => fold_right bump c s
                         | _ => c
                         end) nil gs.

Definition in_bucket (d : list (value * value)) (k g : value) : bool :=
  match dict_lookup g d with
  | Some (VSet s) => set_mem k s
  | _ => false
  end.

Definition count_opt (k : value) (n : nat) : option value :=
  match n with
  | O => None
  | _ => Some (count_rec k (VInt (Z.of_nat n)))
  end.

Definition buckets_canon (d : list (value * value)) : Prop :=
  forall k b, dict_lookup k d = Some b -> exists s, b = VSet s /\ NoDup s.

Lemma tri_of_canon : forall attr pk seps rows, buckets_canon (tri_of attr pk seps rows).
Proof.
  intros * k b E. rewrite tri_of_lookup in E. destruct k; try discriminate.
  destruct (existsb _ _); [ injection E as <- | discriminate ].
  eexists; split; [ reflexivity | apply list_to_set_NoDup ].
Qed.

Lemma lookup_bump_fold : forall k n c s, NoDup s -> dict_lookup k c = count_opt k n ->
    dict_lookup k (fold_right bump c s) = count_opt k (if set_mem k s then S n else n).
Proof.
  induction s as [ | x s IH ]; intros H_nd E; cbn [fold_right]; [ exact E | ].
  inversion H_nd as [ | ? ? H_x H_nd' ]; subst. unfold set_mem; cbn [existsb]; fold (set_mem k s).
  set (C := fold_right bump c s) in *. unfold bump.
  destruct (value_eqb k x) eqn:E_k; cbn [orb].
  1:{ apply value_eqb_eq in E_k; subst x.
      assert (E_s : set_mem k s = false).
      1:{ apply Bool.not_true_iff_false. intros H. apply existsb_exists in H as (z & H_z & E_z).
          apply value_eqb_eq in E_z; subst; contradiction. }
      rewrite dict_lookup_insert_same, (IH H_nd' E), E_s.
      destruct n as [ | n ]; [ reflexivity | ]. cbn [count_opt count_rec record_proj access_record String.eqb Ascii.eqb Bool.eqb apply_int_binop].
      do 4 f_equal. lia. }
  1:{ rewrite dict_lookup_insert_diff by (intros ->; rewrite value_eqb_refl in E_k; discriminate). apply IH; assumption. }
Qed.

Lemma counts_val_lookup : forall d gs k, buckets_canon d ->
    dict_lookup k (counts_val d gs) = count_opt k (List.length (filter (in_bucket d k) gs)).
Proof.
  intros d gs k H_d. induction gs as [ | g gs IH ]; [ reflexivity | ].
  unfold counts_val; cbn [fold_right filter]; fold (counts_val d gs). unfold in_bucket at 1.
  destruct (dict_lookup g d) as [ b | ] eqn:E; [ | exact IH ].
  destruct (H_d _ _ E) as (s & -> & H_nd). rewrite (lookup_bump_fold _ _ _ _ H_nd IH).
  destruct (set_mem k s); reflexivity.
Qed.

Lemma bump_fold_wf : forall c s, dict_wf c -> dict_wf (fold_right bump c s).
Proof.
  induction s; intros; cbn [fold_right]; [ assumption | unfold bump; apply dict_insert_preserve_dict_wf; auto ].
Qed.

Lemma counts_val_wf : forall d gs, dict_wf (counts_val d gs).
Proof.
  induction gs as [ | g gs IH ]; [ exact I | ]. unfold counts_val; cbn [fold_right]; fold (counts_val d gs).
  destruct (dict_lookup g d) as [ v | ]; [ destruct v | ]; try exact IH. apply bump_fold_wf; exact IH.
Qed.

Lemma dict_wf_lookup_In : forall (c : list (value * value)) k v, dict_wf c -> In (k, v) c -> dict_lookup k c = Some v.
Proof.
  induction c as [ | [ k0 v0 ] c IH ]; intros k v H_wf H; [ destruct H | ].
  destruct H_wf as [ H_lt H_wf ]. cbn [dict_lookup]. destruct H as [ E | H ].
  1: injection E as -> ->; rewrite value_eqb_refl; reflexivity.
  destruct (value_eqb k k0) eqn:E; [ | apply IH; assumption ].
  apply value_eqb_eq in E; subst. apply H_lt, value_ltb__value_eqb_false in H. rewrite value_eqb_refl in H. discriminate.
Qed.

Lemma dict_lookup_In : forall (c : list (value * value)) k v, dict_lookup k c = Some v -> In (k, v) c.
Proof.
  induction c as [ | [ k0 v0 ] c IH ]; cbn [dict_lookup In]; intros * H; [ discriminate | ].
  destruct (value_eqb k k0) eqn:E; [ apply value_eqb_eq in E; subst; injection H as ->; left; reflexivity | right; auto ].
Qed.

Lemma In_bag_insert : forall x v b, In x (List.map fst (bag_insert v b)) <-> x = v \/ In x (List.map fst b).
Proof.
  induction b as [ | [ v' n ] b IH ]; cbn [bag_insert List.map fst In]; [ intuition congruence | ].
  destruct (value_ltb v v'); cbn [List.map fst In]; [ intuition congruence | ].
  destruct (value_eqb v v') eqn:E; cbn [List.map fst In].
  1: apply value_eqb_eq in E; subst; intuition congruence.
  rewrite IH. intuition congruence.
Qed.

Lemma In_list_to_bag : forall x l, In x (List.map fst (list_to_bag l)) <-> In x l.
Proof.
  induction l as [ | v l IH ]; [ reflexivity | ]. unfold list_to_bag; cbn [fold_right]; fold (list_to_bag l).
  rewrite In_bag_insert, IH. cbn [In]. intuition congruence.
Qed.

Lemma In_counts : forall d gs e, buckets_canon d ->
    In e (List.map fst (list_to_bag (List.map snd (counts_val d gs)))) <->
      exists k, (0 < List.length (filter (in_bucket d k) gs))%nat /\
                  e = count_rec k (VInt (Z.of_nat (List.length (filter (in_bucket d k) gs)))).
Proof.
  intros * H_d. rewrite In_list_to_bag, in_map_iff. split.
  1:{ intros ([ k v ] & <- & H_in). cbn [snd]. apply dict_wf_lookup_In in H_in; [ | apply counts_val_wf ].
      rewrite counts_val_lookup in H_in by exact H_d. exists k.
      destruct (List.length (filter (in_bucket d k) gs)) as [ | n ]; [ discriminate | ].
      injection H_in as <-. split; [ lia | reflexivity ]. }
  1:{ intros (k & H_pos & ->). eexists (k, _). split; [ reflexivity | ].
      apply dict_lookup_In. rewrite counts_val_lookup by exact H_d.
      destruct (List.length (filter (in_bucket d k) gs)); [ lia | reflexivity ]. }
Qed.

Lemma filter_length_le : forall A (f g : A -> bool) l,
    (forall y, In y l -> f y = true -> g y = true) -> (List.length (filter f l) <= List.length (filter g l))%nat.
Proof.
  induction l as [ | a l IH ]; cbn [filter List.length]; intros H; [ lia | ].
  specialize (IH (fun y H_y => H y (or_intror H_y))).
  destruct (f a) eqn:E1; destruct (g a) eqn:E2; cbn [List.length];
    try (rewrite (H a (or_introl eq_refl) E1) in E2; discriminate); lia.
Qed.

Lemma list_to_set_ext : forall l1 l2 : list value, (forall x, In x l1 <-> In x l2) -> list_to_set l1 = list_to_set l2.
Proof.
  intros * H. apply Permutation_SSorted_eq; [ | apply list_to_set_SSorted | apply list_to_set_SSorted ].
  apply NoDup_Permutation; [ apply list_to_set_NoDup | apply list_to_set_NoDup | ].
  intros x. rewrite !In_list_to_set. apply H.
Qed.

Lemma tri_key_spec : forall ictx attr seps l pk,
    tri_key ictx attr seps l = Some pk ->
    exists tbl id_path aux_path h,
      In (IndexInv tbl id_path aux_path h (tri_fold attr pk seps (EVar h))) ictx /\ l = access_path (ELoc tbl) id_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [tri_key]; intros * H; [ discriminate | ].
  destruct (tri_key_of attr seps l i) eqn:E.
  1:{ injection H as <-. unfold tri_key_of in E. destruct i; try discriminate.
      destruct (tri_fold_of to_idx) as [ [ [ [ attr' pk' ] seps' ] [ ] ] | ] eqn:E_f; try discriminate.
      destruct (_ && _) eqn:E_c; [ | discriminate ]. injection E as <-.
      repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
      repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
      lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst end.
      apply tri_fold_of_spec in E_f. subst. do 4 eexists; split; [ left; reflexivity | reflexivity ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & H_in & H_l).
      do 4 eexists; split; [ right; exact H_in | exact H_l ]. }
Qed.

Lemma tri_filter_of_spec : forall e l r p,
    tri_filter_of e = Some (l, r, p) -> exists t1 t2, e = flatmap_filter_set (EUnop OSetOfList l) r p r t1 t2.
Proof.
  unfold tri_filter_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <-. lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  eauto.
Qed.

Lemma contains_of_spec : forall r p attr q,
    contains_of r p = Some (attr, q) -> p = EBinop OStrContains (EAccess (EVar r) attr) q /\ free_immut_in r q = false.
Proof.
  unfold contains_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <-.
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end. auto.
Qed.

Lemma tri_index_spec : forall ictx attr l pk seps,
    tri_index ictx attr l = Some (pk, seps) ->
    exists tbl id_path aux_path h,
      In (IndexInv tbl id_path aux_path h (tri_fold attr pk seps (EVar h))) ictx /\ l = access_path (ELoc tbl) id_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [tri_index]; intros * H; [ discriminate | ].
  destruct (tri_index_of attr l i) as [ [ pk' seps' ] | ] eqn:E.
  1:{ injection H as <- <-. unfold tri_index_of in E. destruct i; try discriminate.
      destruct (tri_fold_of to_idx) as [ [ [ [ attr' pk0 ] seps0 ] [ ] ] | ] eqn:E_f; try discriminate.
      destruct (_ && _) eqn:E_c; [ | discriminate ]. injection E as <- <-.
      repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
      repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
      lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst end.
      apply tri_fold_of_spec in E_f. subst. do 4 eexists; split; [ left; reflexivity | reflexivity ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & H_in & H_l).
      do 4 eexists; split; [ right; exact H_in | exact H_l ]. }
Qed.

Lemma filter_all : forall A (f : A -> bool) l, (forall y, In y l -> f y = true) -> filter f l = l.
Proof.
  induction l as [ | a l IH ]; cbn [filter]; intros H; [ reflexivity | ].
  rewrite (H a (or_introl eq_refl)), IH by (intros; apply H; right; assumption). reflexivity.
Qed.

Section WithMap4.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_count_keys : forall (store E : locals) s c,
      map.get E "_s" = Some (VSet s) -> map.get E "_c" = Some (VDict c) ->
      interp_expr store E count_keys = VDict (fold_right bump c s).
  Proof.
    intros * E_s E_c. unfold count_keys. rewrite interp_EFold.
    replace (interp_expr store E (ESort LikeSet (EVar "_s"))) with (VList s)
      by (cbn [interp_expr]; unfold get_local; rewrite E_s; reflexivity).
    replace (interp_expr store E (EVar "_c")) with (VDict c) by (cbn [interp_expr]; unfold get_local; rewrite E_c; reflexivity).
    clear E_s E_c. induction s as [ | x s IH ]; [ reflexivity | ]. cbn [fold_right]. rewrite IH.
    set (C := fold_right bump c s). unfold bump. destruct (dict_lookup x C) as [ v | ] eqn:E_l;
      cbn [interp_expr interp_ternop interp_binop interp_atom List.map]; unfold get_local;
      repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ]; rewrite E_l; cbv beta iota;
      repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ]; reflexivity.
  Qed.

  Lemma interp_counts : forall (store env : locals) qs QS tri d ann,
      interp_expr store env qs = VSet QS -> interp_expr store env tri = VDict d -> buckets_canon d ->
      free_immut_in "_g" tri = false -> free_immut_in "_c" tri = false ->
      interp_expr store env (counts qs tri ann) = VDict (counts_val d QS).
  Proof.
    intros * E_qs E_t H_d H_g H_c. unfold counts. rewrite interp_EFold.
    replace (interp_expr store env (ESort LikeSet qs)) with (VList QS) by (cbn [interp_expr]; rewrite E_qs; reflexivity).
    change (interp_expr store env (EAtom (AEmptyDict Unranged ann))) with (VDict nil).
    clear E_qs. induction QS as [ | g gs IH ]; [ reflexivity | ]. cbn [fold_right]. rewrite IH.
    cbn [interp_expr]. rewrite <- (not_free_immut_put_sem tri "_c" store _ _ H_c), <- (not_free_immut_put_sem tri "_g" store _ _ H_g), E_t.
    unfold get_local. rewrite map.get_put_diff, map.get_put_same by discriminate. cbn [interp_binop].
    change (counts_val d (g :: gs))
      with (match dict_lookup g d with Some (VSet s) => fold_right bump (counts_val d gs) s | _ => counts_val d gs end).
    destruct (dict_lookup g d) as [ b | ] eqn:E; [ | rewrite map.get_put_same; reflexivity ].
    destruct (H_d _ _ E) as (s & -> & _). apply interp_count_keys.
    1: apply map.get_put_same.
    1: rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity.
  Qed.

  Definition tri_lookup_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    match tri_lookup_pk ictx e with
    | Some pk => tri_lookup_head pk e
    | None => e
    end.

  Lemma tri_lookup_pk_spec : forall ictx e pk,
      tri_lookup_pk ictx e = Some pk ->
      exists l r p attr seps q tn td qs qn w f ws sh t1 t2 tbl id_path aux_path h,
        e = flatmap_filter_set (EUnop OSetOfList l) r p r t1 t2 /\
          tri_lookup_head pk e = tri_probe (EUnop OTrigrams (pad_expr q)) attr pk seps l tn td r p t1 /\
          p = sim_cond r attr seps q tn td qs qn w f ws sh /\ NoDup [r; qs; qn; w; f; ws; sh] /\
          free_immut_in r q = false /\ (0 < tn)%Z /\
          In (IndexInv tbl id_path aux_path h (tri_fold attr pk seps (EVar h))) ictx /\ l = access_path (ELoc tbl) id_path /\
          has_key ictx [pk] l = true /\ r <> "_e" /\ r <> "_qs" /\
          free_immut_in "_e" p = false /\ free_immut_in "_qs" p = false /\
          free_immut_in "_qs" l = false /\ free_immut_in "_g" l = false /\ free_immut_in "_c" l = false /\
          free_immut_in "_e" l = false.
  Proof.
    unfold tri_lookup_pk; intros * H.
    destruct (tri_filter_of e) as [ [ [ l r ] p ] | ] eqn:E_f; [ | discriminate ].
    destruct (sim_of r p) as [ [ [ [ [ attr seps ] q ] tn ] td ] | ] eqn:E_s; [ | discriminate ].
    destruct (tri_key ictx attr seps l) as [ pk' | ] eqn:E_k; [ | discriminate ].
    destruct (_ && _) eqn:E_c; [ | discriminate ]. injection H as <-.
    assert (E_h : tri_lookup_head pk' e = tri_probe (EUnop OTrigrams (pad_expr q)) attr pk' seps l tn td r p (row_ann e))
      by (unfold tri_lookup_head; rewrite E_f, E_s; reflexivity).
    apply tri_filter_of_spec in E_f as (t1 & t2 & E_e). subst e. cbn [row_ann] in E_h.
    apply sim_of_spec in E_s as (qs & qn & w & f & ws & sh & E_p & H_nd & H_rq & H_tn).
    apply tri_key_spec in E_k as (tbl & id_path & aux_path & h & H_in & E_l).
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
    lazymatch goal with H : forallb _ _ = true |- _ => cbn [forallb] in H end.
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    exists l, r, p, attr, seps, q, tn, td, qs, qn, w, f, ws, sh, t1, t2, tbl, id_path, aux_path, h.
    subst. intuition auto.
  Qed.

  Lemma sim_cond_q_ty : forall (Gstore Genv : tenv) r attr seps q tn td qs qn w f ws sh,
      type_of Gstore Genv (sim_cond r attr seps q tn td qs qn w f ws sh) TBool -> type_of Gstore Genv q TString.
  Proof.
    intros * H. unfold sim_cond, pad_expr in H. inversion H; subst.
    repeat lazymatch goal with
      | H : type_of _ _ (EUnop _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of_unop _ _ _ |- _ => inversion H; subst; clear H
      | H : type_of _ _ (EBinop OConcatString _ _) _ |- _ => inversion H; subst; clear H
      | H : type_of_binop OConcatString _ _ _ |- _ => inversion H; subst; clear H
      end.
    assumption.
  Qed.

  Lemma count_rec_k : forall k n, match count_rec k n with VRecord l => record_proj "k" l | _ => VUnit end = k.
  Proof. reflexivity. Qed.

  Lemma count_rec_n : forall k n, match count_rec k n with VRecord l => record_proj "n" l | _ => VUnit end = n.
  Proof. reflexivity. Qed.

  Lemma probe_tri_free : forall x attr pk seps l, x <> "_tup" -> x <> "_acc" -> free_immut_in x l = false ->
                                                 free_immut_in x (tri_fold attr pk seps l) = false.
  Proof.
    intros * H1 H2 H3. unfold tri_fold, tri_body, pad_expr. cbn [free_immut_in]. rewrite H3.
    apply String.eqb_neq in H1, H2. rewrite H1, H2. cbn [negb andb orb].
    destruct (String.eqb x "_w"), (String.eqb x "_wacc"), (String.eqb x "_g"), (String.eqb x "_gacc"),
      (String.eqb x "_s"); reflexivity.
  Qed.

  Lemma probe_uniq_free : forall x pk l, x <> "_tup" -> x <> "_acc" -> free_immut_in x l = false ->
                                         free_immut_in x (uniq_fold [pk] l) = false.
  Proof.
    intros * H1 H2 H3. unfold uniq_fold, uniq_body; cbn [free_immut_in key_at]. rewrite H3.
    apply String.eqb_neq in H1, H2. rewrite H1, H2. reflexivity.
  Qed.

  Lemma empty_set_ann : forall (Gstore Genv : tenv) t1 t,
      type_of Gstore Genv (EAtom (AEmptySet t1)) (TSet t) -> t1 = None \/ t1 = Some t.
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with H : type_of_atom _ _ |- _ => inversion H; subst; auto end.
  Qed.

  Lemma tri_probe_ty : forall (Gstore Genv : tenv) grams attr pk seps l tn td r p t rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success TString -> access_record rt pk = Success kt ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore Genv grams (TList TString) ->
      type_of Gstore (map.put Genv r (TRecord rt)) p TBool ->
      r <> "_e" -> r <> "_qs" -> free_immut_in "_e" p = false -> free_immut_in "_qs" p = false ->
      free_immut_in "_qs" l = false -> free_immut_in "_g" l = false -> free_immut_in "_c" l = false ->
      free_immut_in "_e" l = false -> t = None \/ t = Some (TRecord rt) ->
      type_of Gstore Genv (tri_probe grams attr pk seps l tn td r p t) (TSet (TRecord rt)).
  Proof.
    intros * H_rwf H_a H_pk H_l H_gr H_p H_re H_rqs H_ep H_qp H_ql H_gl H_cl H_el H_t.
    pose proof (access_record_ty_wf _ _ _ H_rwf H_pk) as H_kt.
    destruct (key_ok_single _ _ _ H_pk) as [ H_kok E_kt ].
    set (CT := TRecord [("k", kt); ("n", TInt)]).
    assert (H_nd2 : NoDup (List.map fst [("k", kt); ("n", TInt)])) by (repeat constructor; cbn [In]; intuition discriminate).
    assert (H_ss : StronglySorted (fun a b => is_true (record_entry_leb a b)) [("k", kt); ("n", TInt)]) by repeat constructor.
    assert (H_ct : type_wf CT) by (constructor; [ exact H_nd2 | exact H_ss | repeat constructor; exact H_kt ]).
    assert (H_ty_n : forall G, map.get G "_e" = Some CT -> type_of Gstore G (EAccess (EVar "_e") "n") TInt)
      by (intros; apply TyEAccess with (tl := [("k", kt); ("n", TInt)]); [ constructor; assumption | reflexivity ]).
    assert (H_ty_k : forall G, map.get G "_e" = Some CT -> type_of Gstore G (EAccess (EVar "_e") "k") kt)
      by (intros; apply TyEAccess with (tl := [("k", kt); ("n", TInt)]); [ constructor; assumption | reflexivity ]).
    apply TyELet with (t1 := TSet TString); [ apply TyEUnop with (t1 := TList TString); [ constructor | exact H_gr ] | ].
    apply TyEFlatmap_Set with (t1 := CT).
    1:{ apply TyEUnop with (t1 := TBag CT); [ constructor | ].
        apply TyEUnop with (t1 := TDict Unranged kt CT); [ constructor | ].
        unfold counts. apply TyEFold with (t1 := TString).
        1: apply TyESort_Set; constructor; get_var.
        1: apply TyEAtom; destruct H_t as [ -> | -> ]; cbn [counts_ann]; try rewrite H_pk; constructor; assumption.
        apply TyEOptMatch with (t1 := TSet kt).
        1:{ apply TyEBinop with (t1 := tri_ty kt) (t2 := TString); [ constructor | | constructor; get_var ].
            apply not_free_immut_put_ty2; [ apply probe_tri_free; [ discriminate | discriminate | exact H_cl ] | ].
            apply not_free_immut_put_ty2; [ apply probe_tri_free; [ discriminate | discriminate | exact H_gl ] | ].
            apply not_free_immut_put_ty2; [ apply probe_tri_free; [ discriminate | discriminate | exact H_ql ] | ].
            apply tri_fold_ty with (rt := rt); assumption. }
        1: constructor; get_var.
        unfold count_keys. apply TyEFold with (t1 := kt).
        1: apply TyESort_Set; constructor; get_var.
        1: constructor; get_var.
        apply TyETernop with (t1 := TDict Unranged kt CT) (t2 := kt) (t3 := CT); [ constructor | constructor; get_var | constructor; get_var | ].
        apply TyERecord with (tl := [("k", kt); ("n", TInt)]); [ reflexivity | | apply Permutation_refl | exact H_nd2 | exact H_ss ].
        cbn [List.map snd]. constructor; [ constructor; get_var | constructor; [ | constructor ] ].
        apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | repeat constructor ].
        apply TyEOptMatch with (t1 := CT).
        1: apply TyEBinop with (t1 := TDict Unranged kt CT) (t2 := kt); [ constructor | constructor; get_var | constructor; get_var ].
        1: repeat constructor.
        1: apply TyEAccess with (tl := [("k", kt); ("n", TInt)]); [ constructor; get_var | reflexivity ]. }
    apply TyEIf.
    1:{ apply TyEUnop with (t1 := TBool); [ constructor | ].
        apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | ].
        1: apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | apply H_ty_n; get_var | repeat constructor ].
        1: apply TyEBinop with (t1 := TInt) (t2 := TInt);
             [ constructor | repeat constructor | apply TyEUnop with (t1 := TSet TString); [ constructor | constructor; get_var ] ]. }
    2: apply TyEAtom; constructor; exact H_rwf.
    apply TyEOptMatch with (t1 := TRecord rt).
    1:{ apply TyEBinop with (t1 := uniq_ty kt rt) (t2 := kt); [ constructor | | apply H_ty_k; get_var ].
        apply not_free_immut_put_ty2; [ apply probe_uniq_free; [ discriminate | discriminate | exact H_el ] | ].
        apply not_free_immut_put_ty2; [ apply probe_uniq_free; [ discriminate | discriminate | exact H_ql ] | ].
        rewrite E_kt. apply uniq_fold_ty; assumption. }
    1: apply TyEAtom; constructor; exact H_rwf.
    apply TyEIf.
    1:{ rewrite Properties.map.put_put_diff by congruence. apply not_free_immut_put_ty2; [ exact H_ep | ].
        rewrite Properties.map.put_put_diff by congruence. apply not_free_immut_put_ty2; [ exact H_qp | exact H_p ]. }
    1: apply TyEBinop with (t1 := TSet (TRecord rt)) (t2 := TRecord rt);
         [ constructor | apply TyEAtom; constructor; exact H_rwf | constructor; apply map.get_put_same ].
    1: apply TyEAtom; constructor; exact H_rwf.
  Qed.

  Definition gram_of (attr seps : string) (x y : value) : bool :=
    match y with
    | VString g => has_gram attr seps g x
    | _ => false
    end.

  (* The probe finds every row the filter keeps, provided each such row has, among the query's trigrams, enough
     for the count test *)
  Lemma interp_tri_probe : forall (store env : locals) grams GS attr pk seps l rows tn td r p t1 t2 t,
      interp_expr store env l = VList rows -> NoDup (List.map (row_key_on [pk]) rows) ->
      (forall x, In x rows -> exists s, row_key attr x = VString s) ->
      interp_expr store env grams = VList GS ->
      r <> "_e" -> r <> "_qs" -> free_immut_in "_e" p = false -> free_immut_in "_qs" p = false ->
      free_immut_in "_qs" l = false -> free_immut_in "_g" l = false -> free_immut_in "_c" l = false ->
      free_immut_in "_e" l = false ->
      (forall x, In x rows -> interp_expr store (map.put env r x) p = VBool true ->
                 forall m, (List.length (filter (gram_of attr seps x) (list_to_set GS)) <= m)%nat ->
                           (0 < m)%nat /\ (tn * Z.of_nat (List.length (list_to_set GS)) <= Z.of_nat m * td)%Z) ->
      interp_expr store env (tri_probe grams attr pk seps l tn td r p t)
      = interp_expr store env (flatmap_filter_set (EUnop OSetOfList l) r p r t1 t2).
  Proof.
    intros * E_rows H_rnd H_text E_gr H_re H_rqs H_ep H_qp H_ql H_gl H_cl H_el H_complete.
    set (D := tri_of attr pk seps rows).
    assert (E_tri : interp_expr store env (tri_fold attr pk seps l) = VDict D)
      by (apply interp_tri_fold; [ exact E_rows | apply Forall_forall; exact H_text ]).
    set (QS := list_to_set GS) in *.
    rewrite interp_flatmap_filter_set.
    replace (interp_expr store env (EUnop OSetOfList l)) with (VSet (list_to_set rows))
      by (cbn [interp_expr]; rewrite E_rows; reflexivity).
    unfold tri_probe.
    change (interp_expr store env (ELet ?a ?x ?b)) with (interp_expr store (map.put env x (interp_expr store env a)) b).
    replace (interp_expr store env (EUnop OSetOfList grams)) with (VSet QS) by (cbn [interp_expr]; rewrite E_gr; reflexivity).
    assert (E_C : interp_expr store (map.put env "_qs" (VSet QS)) (counts (EVar "_qs") (tri_fold attr pk seps l) (counts_ann pk t))
                  = VDict (counts_val D QS)).
    1:{ apply interp_counts.
        1: cbn [interp_expr]; unfold get_local; rewrite map.get_put_same; reflexivity.
        1: rewrite <- not_free_immut_put_sem; [ exact E_tri | apply probe_tri_free; [ discriminate | discriminate | exact H_ql ] ].
        1: apply tri_of_canon.
        1,2: apply probe_tri_free; [ discriminate | discriminate | assumption ]. }
    change (interp_expr store ?E (EFlatmap LikeSet ?e1 ?x ?e2))
      with (match interp_expr store E e1 with
            | VSet l1 => VSet (list_to_set (flat_map (fun v => match interp_expr store (map.put E x v) e2 with
                                                            | VSet l2 => l2
                                                            | _ => nil
                                                            end) l1))
            | _ => VUnit
            end).
    replace (interp_expr store (map.put env "_qs" (VSet QS))
               (EUnop OSetOfBag (EUnop ODictValues (counts (EVar "_qs") (tri_fold attr pk seps l) (counts_ann pk t)))))
      with (VSet (List.map fst (list_to_bag (List.map snd (counts_val D QS))))) by (cbn [interp_expr]; rewrite E_C; reflexivity).
    f_equal. apply list_to_set_ext. intros x.
    assert (E_U : forall v, interp_expr store (map.put (map.put env "_qs" (VSet QS)) "_e" v) (uniq_fold [pk] l)
                            = VDict (uniq_entries [pk] rows)).
    1:{ intros v. rewrite <- (not_free_immut_put_sem _ _ _ _ _ (probe_uniq_free "_e" pk l ltac:(discriminate) ltac:(discriminate) H_el)).
        rewrite <- (not_free_immut_put_sem _ _ _ _ _ (probe_uniq_free "_qs" pk l ltac:(discriminate) ltac:(discriminate) H_ql)).
        rewrite (interp_uniq_fold_of _ [pk] l store env (uniq_fold_of_uniq_fold [pk] l ltac:(repeat constructor; intros []) ltac:(discriminate))).
        rewrite E_rows. reflexivity. }
    assert (E_P : forall v y, interp_expr store (map.put (map.put (map.put env "_qs" (VSet QS)) "_e" v) r y) p
                              = interp_expr store (map.put env r y) p).
    1:{ intros. transitivity (interp_expr store (map.put (map.put env "_qs" (VSet QS)) r y) p).
        1: rewrite Properties.map.put_put_diff by congruence; symmetry; apply not_free_immut_put_sem; exact H_ep.
        1: rewrite Properties.map.put_put_diff by congruence; symmetry; apply not_free_immut_put_sem; exact H_qp. }
    rewrite in_flat_map, filter_In, In_list_to_set. split.
    1:{ intros (e & H_e' & H_x). apply (In_counts _ _ _ (tri_of_canon _ _ _ _)) in H_e' as (k & _ & ->).
        cbn [interp_expr interp_unop interp_binop interp_atom] in H_x. unfold get_local in H_x.
        repeat first [ rewrite map.get_put_same in H_x | rewrite map.get_put_diff in H_x by discriminate ].
        rewrite count_rec_n, count_rec_k, E_U in H_x. cbn [interp_binop apply_int_binop] in H_x.
        destruct (negb _); [ | destruct H_x ].
        destruct (dict_lookup k (uniq_entries [pk] rows)) as [ y | ] eqn:E_y; [ | destruct H_x ].
        rewrite E_P in H_x. apply uniq_lookup_Some in E_y as [ H_y _ ].
        destruct (interp_expr store (map.put env r y) p) as [ | [ | ] | | | | | | | | ] eqn:E_py;
          cbn [interp_binop interp_atom set_insert] in H_x; try solve [ destruct H_x ].
        unfold get_local in H_x. rewrite map.get_put_same in H_x.
        destruct H_x as [ <- | [] ]. rewrite E_py. auto. }
    1:{ intros [ H_x H_px ].
        destruct (interp_expr store (map.put env r x) p) as [ | [ | ] | | | | | | | | ] eqn:E_px; try discriminate.
        set (k := row_key pk x).
        set (m := List.length (filter (in_bucket D k) QS)).
        assert (H_m : (List.length (filter (gram_of attr seps x) QS) <= m)%nat).
        1:{ apply filter_length_le. intros y _ H_y. destruct y; try discriminate. cbn [gram_of] in H_y.
            unfold in_bucket, D. rewrite tri_of_lookup.
            replace (existsb (has_gram attr seps s) rows) with true by (symmetry; apply existsb_exists; exists x; auto).
            apply existsb_exists. exists k. split; [ | apply value_eqb_refl ].
            apply In_list_to_set, in_map, filter_In. auto. }
        destruct (H_complete x H_x E_px m H_m) as [ H_pos H_pass ].
        exists (count_rec k (VInt (Z.of_nat m))). split.
        1: apply (In_counts _ _ _ (tri_of_canon _ _ _ _)); exists k; split; [ exact H_pos | reflexivity ].
        assert (E_lk : dict_lookup k (uniq_entries [pk] rows) = Some x).
        1:{ pose proof (uniq_lookup_filter [pk] k rows H_rnd) as E_f.
            assert (H_in_f : In x (filter (fun v => value_eqb (row_key_on [pk] v) k) rows))
              by (apply filter_In; split; [ exact H_x | apply value_eqb_refl ]).
            rewrite E_f in H_in_f. destruct (dict_lookup _ _); [ destruct H_in_f as [ -> | [] ]; reflexivity | destruct H_in_f ]. }
        cbn [interp_expr interp_unop interp_binop interp_atom]. unfold get_local.
        repeat first [ rewrite map.get_put_same | rewrite map.get_put_diff by discriminate ].
        rewrite count_rec_n, count_rec_k, E_U. cbn [interp_binop apply_int_binop].
        replace (Z.ltb (Z.of_nat m * td) (tn * Z.of_nat (List.length QS))) with false by (symmetry; apply Z.ltb_ge; lia).
        cbn [negb]. rewrite E_lk, E_P, E_px. cbn [interp_binop interp_atom set_insert]. unfold get_local.
        rewrite map.get_put_same. left; reflexivity. }
  Qed.

  Lemma list_to_set_not_nil : forall l : list value, l <> nil -> (0 < List.length (list_to_set l))%nat.
  Proof.
    intros [ | v l ] H; [ contradiction | ]. cbn [list_to_set fold_right].
    destruct (set_insert _ _) eqn:E; [ apply set_insert_not_nil in E; contradiction | cbn [List.length]; lia ].
  Qed.

  Theorem tri_lookup_rule_sound : expr_rule_ictx_sound (locals := locals) tri_lookup_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, tri_lookup_rule.
    intros ictx Gstore H_Gs H_ictx.
    assert (H_core : forall Genv e t pk, tenv_wf Genv -> tri_lookup_pk ictx e = Some pk -> type_of Gstore Genv e t ->
                                         type_of Gstore Genv (tri_lookup_head pk e) t /\
                                           forall store env, holds_all store ictx -> locals_wf Gstore store -> locals_wf Genv env ->
                                                             interp_expr store env (tri_lookup_head pk e) = interp_expr store env e).
    2:{ split.
        1:{ intros e t Genv _ H_Ge H_e. destruct (tri_lookup_pk ictx e) eqn:E; [ | exact H_e ].
            apply H_core; assumption. }
        1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env. destruct (tri_lookup_pk ictx e) eqn:E; [ | reflexivity ].
            apply (H_core Genv e t); assumption. } }
    intros Genv e t pk H_Ge E H_e.
    apply tri_lookup_pk_spec in E
        as (l & r & p & attr & seps & q & tn & td & qs & qn & w & f & ws & sh & t1 & t2 & tbl & id_path & aux_path & h &
            -> & -> & E_p & H_nd & H_rq & H_tn & H_in & E_l & H_key & H_re & H_rqs & H_ep & H_qp & H_ql & H_gl & H_cl & H_el).
    subst l. set (l := access_path (ELoc tbl) id_path) in *.
    inversion H_e; subst t.
    lazymatch goal with H : type_of _ _ (EUnop OSetOfList l) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop OSetOfList _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OSetInsert _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OSetInsert _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar r) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ r _) r = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    lazymatch goal with H : type_of _ _ l (TList ?t) |- _ => rename H into H_l end.
    lazymatch goal with H : type_of _ _ (sim_cond _ _ _ _ _ _ _ _ _ _ _ _) TBool |- _ => rename H into H_p end.
    rewrite Forall_forall in H_ictx.
    destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & _ & H_t).
    destruct (tri_fold_ty_inv _ _ _ _ _ _ _ H_t) as (rt & kt & H_h & H_a & H_pk & _).
    inversion H_h; subst. rewrite map.get_put_same in *.
    lazymatch goal with H : Some _ = Some _ |- _ => injection H as -> end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    lazymatch goal with H : type_wf (TRecord rt) |- _ => rename H into H_rwf end.
    pose proof (sim_cond_q_ty _ _ _ _ _ _ _ _ _ _ _ _ _ _ H_p) as H_q.
    apply not_free_immut_put_ty in H_q; [ | exact H_rq ].
    clearbody l.
    split.
    1:{ apply tri_probe_ty with (kt := kt); try assumption; try (eapply empty_set_ann; eassumption).
        apply TyEUnop with (t1 := TString); [ constructor | ]. unfold pad_expr.
        apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | repeat constructor | ].
        apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | exact H_q | repeat constructor ]. }
    intros store env H_hold H_str H_env.
    destruct (has_key_sound _ _ _ store env H_key H_hold) as (rows & E_rows & H_rnd).
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v. rewrite E_rows in H_v.
    inversion H_v; subst.
    lazymatch goal with H : Forall _ rows |- _ => rename H into H_rows end.
    pose proof (typed_rows_text rows rt attr H_rwf H_rows H_a) as H_text. rewrite Forall_forall in H_text.
    pose proof (type_sound _ _ _ _ H_q H_Gs H_Ge _ _ H_str H_env) as H_qv.
    destruct (interp_expr store env q) as [ | | qv | | | | | | | ] eqn:E_q; inversion H_qv; subst.
    apply (interp_tri_probe store env _ (List.map VString (trigrams (pad qv))) attr pk seps l rows); try assumption.
    1: cbn [interp_expr]; rewrite (interp_pad _ _ q qv E_q); reflexivity.
    intros x H_x E_px m H_m.
    destruct (H_text x H_x) as [ sx E_sx ].
    destruct (sim_cond_shared _ _ _ _ _ _ _ _ _ _ _ _ _ _ x sx qv H_nd H_rq H_tn E_q E_sx E_px) as (wd & H_wd & H_sh).
    set (QS := list_to_set (List.map VString (trigrams (pad qv)))) in *.
    set (WS := list_to_set (List.map VString (trigrams (pad wd)))) in H_sh.
    assert (H_n : (List.length (filter (fun y => set_mem y WS) QS) <= List.length (filter (gram_of attr seps x) QS))%nat).
    1:{ apply filter_length_le. intros y _ H_y. apply existsb_exists in H_y as (z & H_z & E_z).
        apply value_eqb_eq in E_z. subst z. unfold WS in H_z. apply In_list_to_set, in_map_iff in H_z as (g & <- & H_g).
        cbn [gram_of]. unfold has_gram. apply inb_true_iff. unfold row_grams. rewrite E_sx. apply in_flat_map. eauto. }
    assert (H_QS : (0 < List.length QS)%nat)
      by (apply list_to_set_not_nil; intros E; apply map_eq_nil in E; revert E;
          apply trigrams_not_nil; rewrite length_pad; lia).
    set (n0 := List.length (filter (fun y => set_mem y WS) QS)) in *. clearbody n0.
    assert (H_qp0 : (0 < tn * Z.of_nat (List.length QS))%Z) by (apply Z.mul_pos_pos; lia).
    assert (H_n0 : (0 < n0)%nat) by (destruct n0; [ cbn [Z.of_nat] in H_sh; lia | lia ]).
    assert (H_td : (0 < td)%Z)
      by (destruct (Z.le_gt_cases td 0); [ pose proof (Z.mul_nonneg_nonpos (Z.of_nat n0) td ltac:(lia) ltac:(lia)); lia | lia ]).
    split; [ lia | ].
    pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat n0) (Z.of_nat m) td ltac:(lia) ltac:(lia)). lia.
  Qed.

  Definition tri_contains_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    match tri_contains_pk ictx e with
    | Some (pk, seps) => tri_contains_head pk seps e
    | None => e
    end.

  Lemma tri_contains_pk_spec : forall ictx e pk seps,
      tri_contains_pk ictx e = Some (pk, seps) ->
      exists l r attr q t1 t2 tbl id_path aux_path h,
        e = flatmap_filter_set (EUnop OSetOfList l) r (EBinop OStrContains (EAccess (EVar r) attr) q) r t1 t2 /\
          tri_contains_head pk seps e =
            EIf (substr_guard seps q)
              (tri_probe (EUnop OTrigrams q) attr pk seps l 1 1 r (EBinop OStrContains (EAccess (EVar r) attr) q) t1) e /\
          free_immut_in r q = false /\
          In (IndexInv tbl id_path aux_path h (tri_fold attr pk seps (EVar h))) ictx /\ l = access_path (ELoc tbl) id_path /\
          has_key ictx [pk] l = true /\ r <> "_e" /\ r <> "_qs" /\
          free_immut_in "_e" (EBinop OStrContains (EAccess (EVar r) attr) q) = false /\
          free_immut_in "_qs" (EBinop OStrContains (EAccess (EVar r) attr) q) = false /\
          free_immut_in "_qs" l = false /\ free_immut_in "_g" l = false /\ free_immut_in "_c" l = false /\
          free_immut_in "_e" l = false.
  Proof.
    unfold tri_contains_pk; intros * H.
    destruct (tri_filter_of e) as [ [ [ l r ] p ] | ] eqn:E_f; [ | discriminate ].
    destruct (contains_of r p) as [ [ attr q ] | ] eqn:E_s; [ | discriminate ].
    destruct (tri_index ictx attr l) as [ [ pk' seps' ] | ] eqn:E_k; [ | discriminate ].
    destruct (_ && _) eqn:E_c; [ | discriminate ]. injection H as <- <-.
    assert (E_h : tri_contains_head pk' seps' e =
                    EIf (substr_guard seps' q) (tri_probe (EUnop OTrigrams q) attr pk' seps' l 1 1 r p (row_ann e)) e)
      by (unfold tri_contains_head; rewrite E_f, E_s; reflexivity).
    apply tri_filter_of_spec in E_f as (t1 & t2 & E_e). subst e. cbn [row_ann] in E_h.
    apply contains_of_spec in E_s as [ E_p H_rq ].
    apply tri_index_spec in E_k as (tbl & id_path & aux_path & h & H_in & E_l).
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
    lazymatch goal with H : forallb _ _ = true |- _ => cbn [forallb] in H end.
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    subst p. exists l, r, attr, q, t1, t2, tbl, id_path, aux_path, h.
    subst. intuition auto.
  Qed.

  Theorem tri_contains_rule_sound : expr_rule_ictx_sound (locals := locals) tri_contains_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, tri_contains_rule.
    intros ictx Gstore H_Gs H_ictx.
    assert (H_core : forall Genv e t pk seps, tenv_wf Genv -> tri_contains_pk ictx e = Some (pk, seps) ->
                                              type_of Gstore Genv e t ->
                                              type_of Gstore Genv (tri_contains_head pk seps e) t /\
                                                forall store env, holds_all store ictx -> locals_wf Gstore store -> locals_wf Genv env ->
                                                                  interp_expr store env (tri_contains_head pk seps e) = interp_expr store env e).
    2:{ split.
        1:{ intros e t Genv _ H_Ge H_e. destruct (tri_contains_pk ictx e) as [ [ ] | ] eqn:E; [ | exact H_e ].
            eapply H_core; eassumption. }
        1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
            destruct (tri_contains_pk ictx e) as [ [ ] | ] eqn:E; [ | reflexivity ].
            eapply (H_core Genv e t); eassumption. } }
    intros Genv e t pk seps H_Ge E H_e.
    pose proof E as E'.
    apply tri_contains_pk_spec in E
        as (l & r & attr & q & t1 & t2 & tbl & id_path & aux_path & h &
            E_e & -> & H_rq & H_in & E_l & H_key & H_re & H_rqs & H_ep & H_qp & H_ql & H_gl & H_cl & H_el).
    rewrite E_e in H_e |- *.
    subst l. set (l := access_path (ELoc tbl) id_path) in *.
    inversion H_e; subst t.
    lazymatch goal with H : type_of _ _ (EUnop OSetOfList l) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop OSetOfList _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OSetInsert _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OSetInsert _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar r) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ r _) r = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    lazymatch goal with H : type_of _ _ l (TList ?t) |- _ => rename H into H_l end.
    lazymatch goal with H : type_of _ _ (EBinop OStrContains _ _) TBool |- _ => rename H into H_p end.
    pose proof H_p as H_p'.
    inversion H_p'; subst.
    lazymatch goal with H : type_of_binop OStrContains _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ q TString |- _ => rename H into H_q end.
    apply not_free_immut_put_ty in H_q; [ | exact H_rq ].
    rewrite Forall_forall in H_ictx.
    destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & _ & H_t).
    destruct (tri_fold_ty_inv _ _ _ _ _ _ _ H_t) as (rt & kt & H_h & H_a & H_pk & _).
    inversion H_h; subst. rewrite map.get_put_same in *.
    lazymatch goal with H : Some _ = Some _ |- _ => injection H as -> end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    lazymatch goal with H : type_wf (TRecord rt) |- _ => rename H into H_rwf end.
    clearbody l.
    assert (H_g : type_of Gstore Genv (substr_guard seps q) TBool).
    1:{ unfold substr_guard. apply TyEBinop with (t1 := TBool) (t2 := TBool); [ constructor | | ].
        1: apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | repeat constructor | ].
        1: apply TyEUnop with (t1 := TSet TString); [ constructor | ].
        1: apply TyEUnop with (t1 := TList TString); [ constructor | ].
        1: apply TyEUnop with (t1 := TString); [ constructor | exact H_q ].
        apply TyEBinop with (t1 := TList TString) (t2 := TList TString); [ constructor | | ].
        1: apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | repeat constructor | exact H_q ].
        apply TyEBinop with (t1 := TString) (t2 := TList TString); [ constructor | exact H_q | repeat constructor ]. }
    split.
    1:{ apply TyEIf; [ exact H_g | | exact H_e ].
        apply tri_probe_ty with (kt := kt); try assumption; try (eapply empty_set_ann; eassumption).
        apply TyEUnop with (t1 := TString); [ constructor | exact H_q ]. }
    intros store env H_hold H_str H_env.
    pose proof (type_sound _ _ _ _ H_g H_Gs H_Ge _ _ H_str H_env) as H_gv.
    change (interp_expr store env (EIf ?c ?a ?b))
      with (match interp_expr store env c with
            | VBool b0 => if b0 then interp_expr store env a else interp_expr store env b
            | _ => VUnit
            end).
    destruct (interp_expr store env (substr_guard seps q)) as [ | [ | ] | | | | | | | | ] eqn:E_g; inversion H_gv; [ | reflexivity ].
    clear H_gv.
    destruct (has_key_sound _ _ _ store env H_key H_hold) as (rows & E_rows & H_rnd).
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v. rewrite E_rows in H_v.
    inversion H_v; subst.
    lazymatch goal with H : Forall _ rows |- _ => rename H into H_rows end.
    pose proof (typed_rows_text rows rt attr H_rwf H_rows H_a) as H_text. rewrite Forall_forall in H_text.
    pose proof (type_sound _ _ _ _ H_q H_Gs H_Ge _ _ H_str H_env) as H_qv.
    destruct (interp_expr store env q) as [ | | qv | | | | | | | ] eqn:E_q; inversion H_qv; subst.
    set (QS := list_to_set (List.map VString (trigrams qv))).
    unfold substr_guard in E_g. cbn [interp_expr interp_binop interp_unop interp_atom] in E_g. rewrite E_q in E_g.
    cbn [interp_binop interp_unop apply_bool_binop] in E_g. fold QS in E_g.
    injection E_g as E_g. apply Bool.andb_true_iff in E_g as [ E_len E_w ].
    apply Z.ltb_lt in E_len. apply value_eqb_eq in E_w. injection E_w as E_w.
    assert (E_words : words seps qv = [qv]).
    1:{ destruct (words seps qv) as [ | w0 [ | w1 ws ] ]; cbn [List.map] in E_w; try discriminate.
        injection E_w as ->. reflexivity. }
    apply (interp_tri_probe store env _ (List.map VString (trigrams qv)) attr pk seps l rows); try assumption.
    1: cbn [interp_expr interp_unop]; rewrite E_q; reflexivity.
    intros x H_x E_px m H_m. fold QS in H_m |- *.
    destruct (H_text x H_x) as [ sx E_sx ].
    cbn [interp_expr interp_binop] in E_px. unfold get_local in E_px. rewrite map.get_put_same in E_px.
    change (match x with VRecord l0 => record_proj attr l0 | _ => VUnit end) with (row_key attr x) in E_px.
    rewrite <- (not_free_immut_put_sem q r store env x H_rq), E_q, E_sx in E_px.
    cbn [interp_binop] in E_px.
    destruct (String.index 0 qv sx) as [ n | ] eqn:E_i; [ | discriminate ].
    destruct (index_decomp _ _ _ _ E_i) as (a & b & E_s).
    rewrite filter_all in H_m.
    1:{ split; lia. }
    intros y H_y. unfold QS in H_y. apply In_list_to_set, in_map_iff in H_y as (g & <- & H_g').
    destruct (trigrams_inside_word seps qv a b g (words_singleton__sep_free _ _ E_words)
                (In_trigrams_nonempty _ _ H_g') H_g') as (w' & H_w' & H_gw).
    cbn [gram_of]. unfold has_gram. apply inb_true_iff. unfold row_grams. rewrite E_sx, E_s.
    apply in_flat_map. eauto.
  Qed.
End WithMap4.

(* A row's key taken out of the buckets of its trigrams, a bucket it empties dropped *)
Definition tri_remove_body (pk : string) : expr :=
  EOptMatch (EBinop OLookup (EVar "_gacc") (EVar "_g")) (EVar "_gacc") "_s"
    (ELet (EBinop OSetDiff (EVar "_s") (EBinop OSetInsert (EAtom (AEmptySet None)) (EAccess (EVar "_r") pk))) "_s"
       (EIf (EBinop OEq (EVar "_s") (EAtom (AEmptySet None)))
          (EBinop ODelete (EVar "_gacc") (EVar "_g"))
          (ETernop OInsert (EVar "_gacc") (EVar "_g") (EVar "_s")))).

Definition tri_remove (attr pk seps : string) (d : expr) : expr :=
  EFold (EBinop OWords (EAtom (AString seps)) (EAccess (EVar "_r") attr)) d "_w" "_wacc"
    (EFold (EUnop OTrigrams (pad_expr (EVar "_w"))) (EVar "_wacc") "_g" "_gacc" (tri_remove_body pk)).

Definition tri_delete_of (e : expr) : option (string * string * string * expr * expr) :=
  match tri_fold_of e with
  | Some (attr, pk, seps, flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x1) pk') k)) x2 _ _) =>
      if String.eqb x x1 && String.eqb x x2 && String.eqb pk pk' && negb (free_immut_in x k)
      then Some (attr, pk, seps, l, k) else None
  | _ => None
  end.

(* The index of the rows without the one with key k, the row found by the unique index on the key *)
Definition tri_delete_head (e : expr) : expr :=
  match tri_delete_of e with
  | Some (attr, pk, seps, l, k) =>
      EOptMatch (EBinop OLookup (uniq_fold [pk] l) k) (tri_fold attr pk seps l) "_r"
        (tri_remove attr pk seps (tri_fold attr pk seps l))
  | None => e
  end.

Definition tri_delete_ok (ictx : list invariant) (e : expr) : bool :=
  match tri_delete_of e with
  | Some (_, pk, _, l, _) => has_key ictx [pk] l && negb (free_immut_in "_r" l)
  | None => false
  end.

Definition rem_key (k : value) (b : option value) : option value :=
  match b with
  | Some b => let b' := interp_binop OSetDiff b (VSet [k]) in if value_eqb b' (VSet nil) then None else Some b'
  | None => None
  end.

Definition gram_remove (k : value) (g : string) (d : list (value * value)) : list (value * value) :=
  match rem_key k (dict_lookup (VString g) d) with
  | Some b => dict_insert (VString g) b d
  | None => match dict_lookup (VString g) d with
            | Some _ => dict_delete (VString g) d
            | None => d
            end
  end.

Lemma filter_idem : forall A (f : A -> bool) l, filter f (filter f l) = filter f l.
Proof.
  induction l as [ | a l IH ]; cbn [filter]; [ reflexivity | ].
  destruct (f a) eqn:E; cbn [filter]; rewrite ?E, IH; reflexivity.
Qed.

Lemma rem_key_idem : forall k b, rem_key k (rem_key k b) = rem_key k b.
Proof.
  intros k [ b | ]; [ | reflexivity ]. cbn [rem_key].
  destruct b; cbn [interp_binop]; try (cbn [value_eqb]; reflexivity).
  all: try (destruct (value_eqb VUnit (VSet nil)); reflexivity).
  destruct (value_eqb (VSet (filter _ l)) (VSet nil)) eqn:E; [ reflexivity | ].
  cbn [rem_key interp_binop]. rewrite filter_idem, E. reflexivity.
Qed.

Lemma gram_remove_wf : forall k g d, dict_wf d -> dict_wf (gram_remove k g d).
Proof.
  intros * H. unfold gram_remove. destruct (rem_key _ _); [ apply dict_insert_preserve_dict_wf; exact H | ].
  destruct (dict_lookup _ _); [ apply dict_delete_preserve_dict_wf; exact H | exact H ].
Qed.

Lemma fold_gram_remove_wf : forall k gs d, dict_wf d -> dict_wf (fold_right (gram_remove k) d gs).
Proof.
  induction gs; intros; cbn [fold_right]; [ assumption | apply gram_remove_wf; auto ].
Qed.

Lemma lookup_fold_gram_remove : forall k gs d kv,
    dict_wf d ->
    dict_lookup kv (fold_right (gram_remove k) d gs) =
      match kv with
      | VString g => if inb String.eqb g gs then rem_key k (dict_lookup kv d) else dict_lookup kv d
      | _ => dict_lookup kv d
      end.
Proof.
  induction gs as [ | g gs IH ]; intros d kv H_wf; cbn [fold_right inb].
  1: destruct kv; reflexivity.
  pose proof (fold_gram_remove_wf k gs d H_wf) as H_wf'.
  set (d' := fold_right (gram_remove k) d gs) in *.
  assert (IHg := IH d (VString g) H_wf). fold d' in IHg.
  unfold gram_remove. destruct (value_eqb kv (VString g)) eqn:E.
  1:{ apply value_eqb_eq in E; subst kv. rewrite String.eqb_refl.
      destruct (rem_key k (dict_lookup (VString g) d')) as [ b | ] eqn:E_r.
      1:{ rewrite dict_lookup_insert_same. rewrite IHg in E_r.
          destruct (inb String.eqb g gs); [ rewrite rem_key_idem in E_r | ]; symmetry; exact E_r. }
      1:{ assert (H_L : rem_key k (dict_lookup (VString g) d) = None).
          1:{ rewrite IHg in E_r. destruct (inb String.eqb g gs); [ rewrite rem_key_idem in E_r | ]; exact E_r. }
          rewrite H_L. destruct (dict_lookup (VString g) d') eqn:E_l.
          1: apply dict_lookup_delete_same; exact H_wf'.
          1: exact E_l. } }
  1:{ assert (H_ne : kv <> VString g) by (intros ->; rewrite value_eqb_refl in E; discriminate).
      destruct (rem_key k (dict_lookup (VString g) d')).
      1: rewrite dict_lookup_insert_diff by exact H_ne.
      2: destruct (dict_lookup (VString g) d'); [ rewrite dict_lookup_delete_diff by exact H_ne | ].
      all: unfold d'; rewrite IH by exact H_wf; destruct kv; try reflexivity.
      all: destruct (String.eqb g s) eqn:E_g; [ apply String.eqb_eq in E_g; subst; rewrite value_eqb_refl in E; discriminate | reflexivity ]. }
Qed.

Lemma set_canonical_eq : forall l1 l2 : list value,
    StronglySorted (fun v v' => is_true (value_leb v v')) l1 -> NoDup l1 ->
    StronglySorted (fun v v' => is_true (value_leb v v')) l2 -> NoDup l2 ->
    (forall x, In x l1 <-> In x l2) -> l1 = l2.
Proof.
  intros * H_s1 H_n1 H_s2 H_n2 H. apply Permutation_SSorted_eq; [ | assumption | assumption ].
  apply NoDup_Permutation; assumption.
Qed.

Lemma filter_drop_none : forall A (f g : A -> bool) l,
    (forall v, In v l -> f v = true -> g v = true) -> filter f (filter g l) = filter f l.
Proof.
  induction l as [ | a l IH ]; intros H; cbn [filter]; [ reflexivity | ].
  destruct (g a) eqn:E_g; cbn [filter].
  1: destruct (f a); rewrite IH by (intros; apply H; [ right | ]; assumption); reflexivity.
  1:{ destruct (f a) eqn:E_f; [ rewrite (H a (or_introl eq_refl) E_f) in E_g; discriminate | ].
      apply IH. intros; apply H; [ right | ]; assumption. }
Qed.

(* Taking a row's key out of the buckets of its trigrams leaves the index of the other rows *)
Lemma tri_of_remove : forall attr pk seps rows r,
    NoDup (List.map (row_key pk) rows) -> In r rows ->
    fold_right (gram_remove (row_key pk r)) (tri_of attr pk seps rows) (row_grams attr seps r)
    = tri_of attr pk seps (filter (fun v => negb (value_eqb (row_key pk v) (row_key pk r))) rows).
Proof.
  intros * H_nd H_r. set (K := row_key pk r). set (rows' := filter (fun v => negb (value_eqb (row_key pk v) K)) rows).
  assert (H_only : forall v, In v rows -> row_key pk v = K -> v = r)
    by (intros v H_v E; exact (NoDup_map_inj _ _ _ _ _ _ H_nd H_v H_r E)).
  assert (H_in' : forall v, In v rows' <-> In v rows /\ row_key pk v <> K).
  1:{ intros v. unfold rows'. rewrite filter_In, Bool.negb_true_iff.
      split; intros [ H1 H2 ]; split; auto.
      1: intros E; rewrite E, value_eqb_refl in H2; discriminate.
      1: destruct (value_eqb _ _) eqn:E; [ apply value_eqb_eq in E; contradiction | reflexivity ]. }
  apply dict_wf_lookup_ext; [ apply fold_gram_remove_wf, tri_of_wf | apply tri_of_wf | ].
  intros kv. rewrite lookup_fold_gram_remove by apply tri_of_wf. rewrite !tri_of_lookup.
  destruct kv as [ | | g | | | | | | | ]; try reflexivity.
  destruct (inb String.eqb g (row_grams attr seps r)) eqn:E_g.
  1:{ assert (H_rg : has_gram attr seps g r = true) by exact E_g.
      replace (existsb (has_gram attr seps g) rows) with true by (symmetry; apply existsb_exists; eauto).
      cbn [rem_key interp_binop].
      set (S := list_to_set (List.map (row_key pk) (filter (has_gram attr seps g) rows))).
      set (S' := filter (fun v => negb (set_mem v [K])) S).
      assert (H_S' : forall y, In y S' <-> exists v, In v rows' /\ has_gram attr seps g v = true /\ row_key pk v = y).
      1:{ intros y. unfold S', S. rewrite filter_In, In_list_to_set, in_map_iff. split.
          1:{ intros [ (v & <- & H_v) H_k ]. apply filter_In in H_v as [ H_v H_vg ].
              exists v. split; [ apply H_in'; split; [ exact H_v | ] | auto ].
              intros E. cbn [set_mem existsb] in H_k. rewrite E, value_eqb_refl in H_k. discriminate. }
          1:{ intros (v & H_v & H_vg & <-). apply H_in' in H_v as [ H_v H_vk ].
              split; [ exists v; split; [ reflexivity | apply filter_In; auto ] | ].
              cbn [set_mem existsb]. rewrite Bool.orb_false_r.
              destruct (value_eqb _ _) eqn:E; [ apply value_eqb_eq in E; contradiction | reflexivity ]. } }
      assert (E_S' : S' = list_to_set (List.map (row_key pk) (filter (has_gram attr seps g) rows'))).
      1:{ apply set_canonical_eq.
          1: apply filter_preserve_SSorted, list_to_set_SSorted.
          1: apply NoDup_filter, list_to_set_NoDup.
          1: apply list_to_set_SSorted.
          1: apply list_to_set_NoDup.
          intros y. rewrite H_S', In_list_to_set, in_map_iff. split.
          1: intros (v & H_v & H_vg & <-); exists v; split; [ reflexivity | apply filter_In; auto ].
          1: intros (v & <- & H_v); apply filter_In in H_v as [ ? ? ]; eauto. }
      destruct (existsb (has_gram attr seps g) rows') eqn:E_ex.
      1:{ apply existsb_exists in E_ex as (v & H_v & H_vg).
          assert (H_ne : S' <> nil) by (intros E; pose proof (proj2 (H_S' (row_key pk v)) ltac:(eauto)) as H; rewrite E in H; destruct H).
          destruct S' as [ | y S'' ] eqn:E_s; [ contradiction | ]. cbn [value_eqb].
          replace (value_eqb (VSet (y :: S'')) (VSet nil)) with false by (unfold value_eqb; cbn; reflexivity).
          rewrite E_S'. reflexivity. }
      1:{ assert (E_nil : S' = nil).
          1:{ destruct S' as [ | y S'' ] eqn:E_s; [ reflexivity | exfalso ].
              assert (H_y : In y (y :: S'')) by (left; reflexivity).
              apply H_S' in H_y as (v & H_v & H_vg & _).
              apply Bool.not_true_iff_false in E_ex. apply E_ex, existsb_exists. eauto. }
          rewrite E_nil. reflexivity. } }
  1:{ assert (E_f : filter (has_gram attr seps g) rows' = filter (has_gram attr seps g) rows).
      1:{ unfold rows'. apply filter_drop_none. intros v H_v H_vg. apply Bool.negb_true_iff.
          destruct (value_eqb (row_key pk v) K) eqn:E; [ | reflexivity ].
          apply value_eqb_eq, H_only in E; [ subst v; unfold has_gram in H_vg; rewrite E_g in H_vg; discriminate | exact H_v ]. }
      assert (E_ex : existsb (has_gram attr seps g) rows' = existsb (has_gram attr seps g) rows).
      1:{ destruct (existsb (has_gram attr seps g) rows) eqn:E1, (existsb (has_gram attr seps g) rows') eqn:E2; try reflexivity.
          1:{ apply existsb_exists in E1 as (v & H_v & H_vg).
              assert (H : In v (filter (has_gram attr seps g) rows')) by (rewrite E_f; apply filter_In; auto).
              apply filter_In in H as [ H _ ]. apply Bool.not_true_iff_false in E2. exfalso; apply E2, existsb_exists; eauto. }
          1:{ apply existsb_exists in E2 as (v & H_v & H_vg).
              assert (H : In v (filter (has_gram attr seps g) rows)) by (rewrite <- E_f; apply filter_In; auto).
              apply filter_In in H as [ H _ ]. apply Bool.not_true_iff_false in E1. exfalso; apply E1, existsb_exists; eauto. } }
      rewrite E_ex, E_f. reflexivity. }
Qed.

Lemma tri_delete_of_spec : forall e attr pk seps l k,
    tri_delete_of e = Some (attr, pk, seps, l, k) ->
    exists x t1 t2,
      e = tri_fold attr pk seps (flatmap_filter_list l x (EUnop ONot (EBinop OEq (EAccess (EVar x) pk) k)) x t1 t2) /\
        free_immut_in x k = false.
Proof.
  unfold tri_delete_of; intros * H.
  destruct (tri_fold_of e) as [ [ [ [ attr' pk' ] seps' ] u ] | ] eqn:E; [ | discriminate ].
  apply tri_fold_of_spec in E. subst e.
  repeat (destruct_match_hyp; try discriminate). injection H as <- <- <- <- <-.
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
  eauto.
Qed.

Lemma tri_fold_free : forall x attr pk seps l,
    x <> "_tup" -> x <> "_acc" -> free_immut_in x l = false -> free_immut_in x (tri_fold attr pk seps l) = false.
Proof.
  intros * H1 H2 H3. unfold tri_fold, tri_body, pad_expr. cbn [free_immut_in]. rewrite H3.
  apply String.eqb_neq in H1, H2. rewrite H1, H2. cbn [negb andb orb].
  destruct (String.eqb x "_w"), (String.eqb x "_wacc"), (String.eqb x "_g"), (String.eqb x "_gacc"),
    (String.eqb x "_s"); reflexivity.
Qed.

Section WithMap5.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma interp_gram_remove_fold : forall pk (store env : locals) rv gs d,
      map.get env "_r" = Some rv ->
      fold_right (fun g a => interp_expr store (map.put (map.put env "_g" g) "_gacc" a) (tri_remove_body pk))
        (VDict d) (List.map VString gs)
      = VDict (fold_right (gram_remove (row_key pk rv)) d gs).
  Proof.
    intros * H_r. induction gs as [ | g gs IH ]; cbn [List.map fold_right]; [ reflexivity | ].
    rewrite IH. unfold tri_remove_body. cbn [interp_expr]. unfold get_local.
    rewrite !map.get_put_same, map.get_put_diff, map.get_put_same by discriminate.
    cbn [interp_binop]. set (A := fold_right (gram_remove (row_key pk rv)) d gs). unfold gram_remove.
    destruct (dict_lookup (VString g) A) as [ b | ] eqn:E; cbn [rem_key].
    2: reflexivity.
    cbn [interp_expr interp_atom interp_binop]. unfold get_local.
    rewrite !map.get_put_same, !map.get_put_diff by discriminate. rewrite map.get_put_same, H_r.
    rewrite !map.get_put_diff by discriminate. rewrite map.get_put_same.
    change (match rv with VRecord l => record_proj pk l | _ => VUnit end) with (row_key pk rv).
    cbn [set_insert]. destruct (value_eqb _ _); cbn [interp_binop interp_ternop]; reflexivity.
  Qed.

  Lemma interp_tri_remove : forall attr pk seps (store env : locals) d rv s D,
      map.get env "_r" = Some rv -> row_key attr rv = VString s -> interp_expr store env d = VDict D ->
      interp_expr store env (tri_remove attr pk seps d) = VDict (fold_right (gram_remove (row_key pk rv)) D (row_grams attr seps rv)).
  Proof.
    intros * H_r H_s E_d. unfold tri_remove, row_grams. rewrite H_s, interp_EFold.
    replace (interp_expr store env (EBinop OWords (EAtom (AString seps)) (EAccess (EVar "_r") attr)))
      with (VList (List.map VString (words seps s))).
    2:{ cbn [interp_expr interp_atom]. unfold get_local. rewrite H_r.
        change (match rv with VRecord l => record_proj attr l | _ => VUnit end) with (row_key attr rv).
        rewrite H_s. reflexivity. }
    rewrite E_d. generalize (words seps s). intros ws.
    induction ws as [ | w ws IH ]; cbn [List.map fold_right flat_map]; [ reflexivity | ].
    rewrite IH, interp_EFold.
    change (interp_expr store ?en (EUnop OTrigrams ?e)) with (interp_unop OTrigrams (interp_expr store en e)).
    rewrite (interp_pad _ _ (EVar "_w") w) by (cbn [interp_expr]; unfold get_local;
                                              rewrite map.get_put_diff, map.get_put_same by discriminate; reflexivity).
    cbn [interp_unop]. change (interp_expr store ?en (EVar "_wacc")) with (get_local en "_wacc").
    unfold get_local at 1. rewrite map.get_put_same. rewrite fold_right_app.
    apply interp_gram_remove_fold. rewrite !map.get_put_diff by discriminate. exact H_r.
  Qed.

  Lemma tri_remove_ty : forall (Gstore Genv : tenv) attr pk seps d rt kt,
      type_wf (TRecord rt) -> access_record rt attr = Success TString -> access_record rt pk = Success kt ->
      map.get Genv "_r" = Some (TRecord rt) -> type_of Gstore Genv d (tri_ty kt) ->
      type_of Gstore Genv (tri_remove attr pk seps d) (tri_ty kt).
  Proof.
    intros * H_wf H_a H_pk H_r H_d. unfold tri_remove, tri_remove_body, pad_expr, tri_ty in *.
    pose proof (access_record_ty_wf _ _ _ H_wf H_pk) as H_kt.
    apply TyEFold with (t1 := TString).
    1: apply TyEBinop with (t1 := TString) (t2 := TString);
         [ constructor | repeat constructor | econstructor; [ constructor; exact H_r | exact H_a ] ].
    1: exact H_d.
    apply TyEFold with (t1 := TString).
    1:{ apply TyEUnop with (t1 := TString); [ constructor | ].
        apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | repeat constructor | ].
        apply TyEBinop with (t1 := TString) (t2 := TString); [ constructor | constructor; get_var | repeat constructor ]. }
    1: constructor; get_var.
    apply TyEOptMatch with (t1 := TSet kt).
    1: apply TyEBinop with (t1 := TDict Unranged TString (TSet kt)) (t2 := TString);
         [ constructor | constructor; get_var | constructor; get_var ].
    1: constructor; get_var.
    apply TyELet with (t1 := TSet kt).
    1:{ apply TyEBinop with (t1 := TSet kt) (t2 := TSet kt); [ constructor | constructor; get_var | ].
        apply TyEBinop with (t1 := TSet kt) (t2 := kt); [ constructor | apply TyEAtom; constructor; exact H_kt | ].
        econstructor; [ constructor; repeat (rewrite map.get_put_diff by discriminate); exact H_r | exact H_pk ]. }
    apply TyEIf.
    1: apply TyEBinop with (t1 := TSet kt) (t2 := TSet kt); [ constructor | constructor; get_var | apply TyEAtom; constructor; exact H_kt ].
    1: apply TyEBinop with (t1 := TDict Unranged TString (TSet kt)) (t2 := TString);
         [ constructor | constructor; get_var | constructor; get_var ].
    1: apply TyETernop with (t1 := TDict Unranged TString (TSet kt)) (t2 := TString) (t3 := TSet kt);
         [ constructor | constructor; get_var | constructor; get_var | constructor; get_var ].
  Qed.

  Definition tri_delete_rule (ictx : list invariant) (_ : tenv) (e : expr) : expr :=
    if tri_delete_ok ictx e then tri_delete_head e else e.
  Theorem tri_delete_rule_sound : expr_rule_ictx_sound (locals := locals) tri_delete_rule.
  Proof.
    apply (gated_ictx_expr_rule_ictx_sound (fun ictx _ => tri_delete_ok ictx)).
    unfold tri_delete_ok, tri_delete_head; intros * H_Gs H_Ge _ H_ok H_e.
    destruct (tri_delete_of e) as [ [ [ [ [ attr pk ] seps ] l ] k ] | ] eqn:E; [ | discriminate ].
    apply Bool.andb_true_iff in H_ok as [ H_key H_rl ]. apply Bool.negb_true_iff in H_rl.
    apply tri_delete_of_spec in E as (x & t1 & t2 & -> & H_xk).
    destruct (tri_fold_ty_inv _ _ _ _ _ _ _ H_e) as (rt & kt & H_F & H_a & H_pk & ->).
    apply filter_ty_inv in H_F as (tr & E_tr & H_l & H_p). injection E_tr as <-.
    inversion H_p; subst.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OEq _ _) TBool |- _ => rename H into H_c end.
    destruct (key_cond_ty_inv _ _ _ _ _ _ H_c H_xk) as (rt' & kt' & E_rt & H_pk' & H_k). injection E_rt as <-.
    rewrite H_pk in H_pk'. injection H_pk' as <-.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    lazymatch goal with H : type_wf (TRecord rt) |- _ => rename H into H_rwf end.
    destruct (key_ok_single _ _ _ H_pk) as [ H_kok E_kt ].
    assert (H_tf : free_immut_in "_r" (tri_fold attr pk seps l) = false)
      by (apply tri_fold_free; [ discriminate | discriminate | exact H_rl ]).
    split.
    1:{ apply TyEOptMatch with (t1 := TRecord rt).
        1: apply TyEBinop with (t1 := uniq_ty kt rt) (t2 := kt); [ constructor | rewrite E_kt; apply uniq_fold_ty; assumption | exact H_k ].
        1: apply tri_fold_ty with (rt := rt); assumption.
        apply tri_remove_ty with (rt := rt); try assumption; [ apply map.get_put_same | ].
        apply not_free_immut_put_ty2; [ exact H_tf | apply tri_fold_ty with (rt := rt); assumption ]. }
    intros store env H_h H_str H_env.
    destruct (has_key_sound _ _ _ store env H_key H_h) as (rows & E_rows & H_rnd).
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v. rewrite E_rows in H_v. inversion H_v; subst.
    lazymatch goal with H : Forall _ rows |- _ => rename H into H_rows end.
    pose proof (typed_rows_text rows rt attr H_rwf H_rows H_a) as H_text.
    set (K := interp_expr store env k).
    rewrite (interp_tri_fold _ _ _ _ _ _ (filter (fun v => negb (value_eqb (row_key pk v) K)) rows)).
    2:{ rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key pk v) K)).
        1: rewrite E_rows; reflexivity.
        intros v. transitivity (interp_unop ONot (interp_expr store (map.put env x v) (EBinop OEq (EAccess (EVar x) pk) k)));
          [ reflexivity | rewrite interp_eq_key by exact H_xk; reflexivity ]. }
    2: apply Forall_filter; exact H_text.
    change (interp_expr store env (EOptMatch ?a ?b ?y ?c))
      with (match interp_expr store env a with
            | VOption None => interp_expr store env b
            | VOption (Some v) => interp_expr store (map.put env y v) c
            | _ => VUnit
            end).
    change (interp_expr store env (EBinop OLookup ?a ?b)) with (interp_binop OLookup (interp_expr store env a) (interp_expr store env b)).
    rewrite (interp_uniq_fold_of _ [pk] l store env (uniq_fold_of_uniq_fold [pk] l ltac:(repeat constructor; intros []) ltac:(discriminate))).
    rewrite E_rows. cbn [uniq_of interp_binop]. fold K.
    destruct (dict_lookup K (uniq_entries [pk] rows)) as [ r | ] eqn:E_r.
    1:{ apply uniq_lookup_Some in E_r as [ H_r E_k ]. cbn [row_key_on key_of_pairs List.map] in E_k.
        rewrite Forall_forall in H_text. destruct (H_text r H_r) as [ sr E_sr ].
        rewrite (interp_tri_remove _ _ _ _ _ _ r sr (tri_of attr pk seps rows) (map.get_put_same _ _ _) E_sr).
        1: rewrite tri_of_remove, E_k; [ reflexivity | exact H_rnd | exact H_r ].
        rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_tf).
        apply interp_tri_fold; [ exact E_rows | apply Forall_forall; exact H_text ]. }
    1:{ rewrite filter_all.
        1: apply interp_tri_fold; [ exact E_rows | exact H_text ].
        intros v H_vin. apply Bool.negb_true_iff. destruct (value_eqb _ _) eqn:E; [ | reflexivity ].
        apply value_eqb_eq in E. exfalso. exact (uniq_lookup_None _ _ _ E_r v H_vin E). }
  Qed.
End WithMap5.
