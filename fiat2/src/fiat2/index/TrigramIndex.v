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

Lemma In_set_insert : forall p v (l : list value), In p (set_insert v l) <-> p = v \/ In p l.
Proof.
  intros. split; [ apply set_insert_incl | ].
  induction l as [ | v' l IH ]; cbn [set_insert In]; intros H.
  1: destruct H as [ -> | [] ]; left; reflexivity.
  destruct (value_ltb v v'); [ destruct H as [ -> | H ]; [ left; reflexivity | right; exact H ] | ].
  destruct (value_eqb v v') eqn:E.
  1: apply value_eqb_eq in E; subst v'; destruct H as [ -> | H ]; [ left; reflexivity | exact H ].
  destruct H as [ -> | [ -> | H ] ].
  1: right; apply IH; left; reflexivity.
  1: left; reflexivity.
  1: right; apply IH; right; exact H.
Qed.

Lemma In_list_to_set : forall p (l : list value), In p (list_to_set l) <-> In p l.
Proof.
  induction l as [ | v l IH ]; cbn [list_to_set fold_right In]; [ reflexivity | ].
  fold (list_to_set l). rewrite In_set_insert, IH. split; intros [ -> | H ]; auto.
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

  Ltac get_var := repeat (rewrite map.get_put_diff by discriminate); apply map.get_put_same.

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

  Theorem tri_read_rule_sound : ictx_rule_sound (locals := locals) tri_read_rule.
  Proof.
    unfold ictx_rule_sound, preserve_ty, preserve_sem, tri_read_rule, tri_read_head.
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
