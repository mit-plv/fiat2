Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound
  fiat2.Utils fiat2.TransfSound fiat2.Invariant fiat2.FlatmapForms fiat2.constraint.KeyCheck.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Permutation ZArith.
Import ListNotations.
Local Open Scope bool_scope.

(* Rewrites of the general guard elaboration emits for a ConstraintInv on the
   written table, at a write that adds one row or only removes rows.  Each is
   equal to the general guard in a store where the invariant context holds.

   - a condition that does not read the table is tested on the added row only,
     and needs no test for a removing write;
   - a key is tested by a lookup of the added row's key, and needs no test for
     a removing write;
   - a key is tested at an update by another key by a lookup of the updated
     row's new key, and needs no test if the update keeps it;
   - a key needs no test at a write that replaces the rows with key k on ka by
     one row with key k, if ka is among its attributes;
   - a foreign key needs no test at an update that keeps the referencing
     attribute or sets it to none.

   At a write to the table a foreign key refers to, an insert or an update that
   keeps the referenced attribute needs no test, and a delete by the referenced
   attribute is tested by a lookup of the deleted key among the referencing rows. *)

Definition cons_onto (tbl : string) (e : expr) : option expr :=
  match e with
  | EBinop OCons row (ELoc tbl') => if String.eqb tbl tbl' then Some row else None
  | _ => None
  end.

Definition snoc_onto (tbl : string) (e : expr) : option expr :=
  match e with
  | EBinop OConcat (ELoc tbl') (EBinop OCons row (EAtom (ANil _))) =>
      if String.eqb tbl tbl' then Some row else None
  | _ => None
  end.

Definition filter_of (tbl : string) (e : expr) : option (string * expr) :=
  match e with
  | EFlatmap LikeList (ELoc tbl') x
      (EIf p (EBinop OCons (EVar y) (EAtom (ANil _))) (EAtom (ANil _))) =>
      if String.eqb tbl tbl' && String.eqb x y then Some (x, p) else None
  | _ => None
  end.

Definition update_on (tbl : string) (e : expr) : option (string * string * expr * expr) :=
  match update_of e with
  | Some (ELoc tbl', x, ka, k, new) => if String.eqb tbl tbl' then Some (x, ka, k, new) else None
  | _ => None
  end.

Definition upsert_on (tbl : string) (e : expr) : option (expr * string * string * expr) :=
  match e with
  | EBinop OCons row
      (EFlatmap LikeList (ELoc tbl') x
         (EIf (EUnop ONot (EBinop OEq (EAccess (EVar x1) ka) k)) (EBinop OCons (EVar x2) (EAtom (ANil _)))
            (EAtom (ANil _)))) =>
      if String.eqb tbl tbl' && String.eqb x x1 && String.eqb x x2 && negb (free_immut_in x k)
      then Some (row, x, ka, k) else None
  | _ => None
  end.

Inductive write_shape : Type :=
| WCons (row : expr)
| WSnoc (row : expr)
| WFilter (x : string) (p : expr)
| WUpdate (x ka : string) (k new : expr)
| WUpsert (row : expr) (x ka : string) (k : expr)
| WOther.

Definition classify_write (tbl : string) (e : expr) : write_shape :=
  match cons_onto tbl e with
  | Some row => WCons row
  | None =>
      match snoc_onto tbl e with
      | Some row => WSnoc row
      | None =>
          match filter_of tbl e with
          | Some (x, p) => WFilter x p
          | None =>
              match update_on tbl e with
              | Some (x, ka, k, new) => WUpdate x ka k new
              | None =>
                  match upsert_on tbl e with
                  | Some (row, x, ka, k) => WUpsert row x ka k
                  | None => WOther
                  end
              end
          end
      end
  end.

Fixpoint attrs_of_conj (e : expr) : list string :=
  match e with
  | EBinop OEq (EAccess _ a) _ => [a]
  | EBinop OAnd (EBinop OEq (EAccess _ a) _) rest => a :: attrs_of_conj rest
  | _ => []
  end.

Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | a :: l => negb (existsb (String.eqb a) l) && nodupb l
  end.

(* The key a constraint declares, if it is one, with any binder names *)
Definition key_of (row_ty : type) (tbl row : string) (cond : expr) : option (list string) :=
  match row_ty, cond with
  | TRecord rt,
    EBinop OEq
      (EUnop OLength
         (EFlatmap LikeList (ELoc tbl') r2
            (EIf p (EBinop OCons (EVar r2') (EAtom (ANil _))) (EAtom (ANil _)))))
      (EAtom (AInt n)) =>
      if String.eqb tbl tbl' && String.eqb r2 r2' && negb (String.eqb r2 row) && Z.eqb n 1
         && expr_eqb p (eq_on_attrs (attrs_of_conj p) (EVar r2) (EVar row))
         && nodupb (attrs_of_conj p)
         && forallb (fun a => existsb (String.eqb a) (List.map fst rt)) (attrs_of_conj p)
      then Some (attrs_of_conj p) else None
  | _, _ => None
  end.

(* Whether the updated row new, which reads the row as x, keeps its attributes attrs *)
Definition preserves (attrs : list string) (x : string) (new : expr) : bool :=
  forallb (fun a => match field_at new [a] with
                    | Some (EAccess (EVar x') a') => String.eqb x x' && String.eqb a a'
                    | _ => false
                    end) attrs.

(* Whether the updated row new sets its attribute attr to none *)
Definition clears (attr : string) (new : expr) : bool :=
  match field_at new [attr] with
  | Some (EAtom (ANone _)) => true
  | _ => false
  end.

Definition is_key_on (ictx : list invariant) (row_ty : type) (tbl a : string) : bool :=
  existsb (fun i => match i with
                    | ConstraintInv tbl' nil row cond =>
                        String.eqb tbl tbl' && match key_of row_ty tbl row cond with
                                               | Some [a'] => String.eqb a a'
                                               | _ => false
                                               end
                    | _ => false
                    end) ictx.

(* No row other than the one with key k on ka has the key on attrs of the row
   it is updated to *)
Definition update_guard (tbl : string) (attrs : list string) (x ka : string) (k new : expr) : expr :=
  EBinop OEq
    (EFlatmap LikeList (flatmap_filter_list (ELoc tbl) x (EBinop OEq (EAccess (EVar x) ka) k) x None None) x
       (flatmap_filter_list
          (flatmap_filter_list (ELoc tbl) pk_scan (eq_on_attrs attrs (EVar pk_scan) new) pk_scan None None)
          pk_scan (EUnop ONot (EBinop OEq (EAccess (EVar pk_scan) ka) k)) pk_scan None None))
    (EAtom (ANil None)).

(* Whether the row's attribute ka is k *)
Definition keyed_by (row : expr) (ka : string) (k : expr) : bool :=
  match field_at row [ka] with
  | Some k' => expr_eqb k' k
  | None => false
  end.

(* The foreign key a constraint on rows named row declares, if it is one *)
Definition fk_of (row : string) (cond : expr) : option (string * string * string) :=
  match cond with
  | EOptMatch (EAccess (EVar r) attr) _ k
      (EUnop ONot (EBinop OEq (EFlatmap LikeBag (EUnop OBagOfList (ELoc ref)) c
                                 (EIf (EBinop OEq (EAccess _ ref_attr) _) _ _)) _)) =>
      if String.eqb r row && negb (String.eqb c k) && negb (String.eqb r k)
         && expr_eqb (erase_annot cond) (erase_annot (fk_cond_at ref ref_attr attr r c k))
      then Some (ref, ref_attr, attr) else None
  | _ => None
  end.

Definition cheap_guard (ictx : list invariant) (row_ty : type) (tbl row : string) (cond e : expr) : option expr :=
  match classify_write tbl e with
  | WCons r | WSnoc r =>
      if loc_in tbl cond
      then option_map (fun attrs => unique_guard_let tbl attrs r) (key_of row_ty tbl row cond)
      else Some (ELet r row cond)
  | WFilter _ _ =>
      if loc_in tbl cond
      then option_map (fun _ => EAtom (ABool true)) (key_of row_ty tbl row cond)
      else Some (EAtom (ABool true))
  | WUpdate x ka k new =>
      if loc_in tbl cond then
        match key_of row_ty tbl row cond with
        | Some attrs =>
            if preserves attrs x new then Some (EAtom (ABool true))
            else if is_key_on ictx row_ty tbl ka && negb (String.eqb x pk_scan)
                    && negb (free_immut_in pk_scan new) && negb (free_immut_in pk_scan k)
                 then Some (update_guard tbl attrs x ka k new) else None
        | None => None
        end
      else
        match fk_of row cond with
        | Some (_, _, attr) => if preserves [attr] x new || clears attr new then Some (EAtom (ABool true)) else None
        | None => None
        end
  | WUpsert r _ ka k =>
      if loc_in tbl cond then
        match key_of row_ty tbl row cond with
        | Some attrs => if existsb (String.eqb ka) attrs && keyed_by r ka k then Some (EAtom (ABool true)) else None
        | None => None
        end
      else Some (ELet r row cond)
  | WOther => None
  end.

Lemma cons_onto_eq : forall tbl e row,
    cons_onto tbl e = Some row -> e = EBinop OCons row (ELoc tbl).
Proof.
  unfold cons_onto; intros * H.
  destruct e; try discriminate.
  destruct o; try discriminate.
  destruct e2; try discriminate.
  destruct (String.eqb tbl x) eqn:E; try discriminate.
  rewrite eqb_eq in E; subst. injection H as H; subst. reflexivity.
Qed.

Lemma snoc_onto_eq : forall tbl e row,
    snoc_onto tbl e = Some row ->
    exists t, e = EBinop OConcat (ELoc tbl) (EBinop OCons row (EAtom (ANil t))).
Proof.
  unfold snoc_onto; intros * H.
  destruct e; try discriminate.
  destruct o; try discriminate.
  destruct e1; try discriminate.
  destruct e2; try discriminate.
  destruct o; try discriminate.
  destruct e2_2; try discriminate.
  destruct a; try discriminate.
  destruct (String.eqb tbl x) eqn:E; try discriminate.
  rewrite eqb_eq in E; subst. injection H as H; subst. eexists; reflexivity.
Qed.

Lemma filter_of_eq : forall tbl e x p,
    filter_of tbl e = Some (x, p) ->
    exists t1 t2, e = flatmap_filter_list (ELoc tbl) x p x t1 t2.
Proof.
  unfold filter_of; intros * H.
  repeat lazymatch type of H with
    | (match ?y with _ => _ end) = _ => destruct y eqn:?; try discriminate
    end.
  lazymatch goal with
    E : (_ && _)%bool = true |- _ =>
      rewrite Bool.andb_true_iff in E; destruct E as [ E1 E2 ];
      rewrite eqb_eq in E1, E2; subst
  end.
  injection H as H1 H2; subst. eauto.
Qed.

Lemma classify_write_cons : forall tbl e row,
    classify_write tbl e = WCons row -> e = EBinop OCons row (ELoc tbl).
Proof.
  unfold classify_write; intros * H.
  destruct (cons_onto tbl e) as [ r | ] eqn:E.
  1:{ injection H as H; subst. apply cons_onto_eq; exact E. }
  1: destruct (snoc_onto tbl e) as [ | ]; try discriminate.
  1: destruct (filter_of tbl e) as [ [ ] | ]; [ discriminate | ].
  1: destruct (update_on tbl e) as [ [ [ [ ] ] ] | ]; [ discriminate | ].
  1: destruct (upsert_on tbl e) as [ [ [ [ ] ] ] | ]; discriminate.
Qed.

Lemma classify_write_snoc : forall tbl e row,
    classify_write tbl e = WSnoc row ->
    exists t, e = EBinop OConcat (ELoc tbl) (EBinop OCons row (EAtom (ANil t))).
Proof.
  unfold classify_write; intros * H.
  destruct (cons_onto tbl e) as [ r | ]; try discriminate.
  destruct (snoc_onto tbl e) as [ r | ] eqn:E.
  1:{ injection H as H; subst. apply snoc_onto_eq; exact E. }
  1: destruct (filter_of tbl e) as [ [ ] | ]; [ discriminate | ].
  1: destruct (update_on tbl e) as [ [ [ [ ] ] ] | ]; [ discriminate | ].
  1: destruct (upsert_on tbl e) as [ [ [ [ ] ] ] | ]; discriminate.
Qed.

Lemma classify_write_filter : forall tbl e x p,
    classify_write tbl e = WFilter x p ->
    exists t1 t2, e = flatmap_filter_list (ELoc tbl) x p x t1 t2.
Proof.
  unfold classify_write; intros * H.
  destruct (cons_onto tbl e); try discriminate.
  destruct (snoc_onto tbl e); try discriminate.
  destruct (filter_of tbl e) as [ [ y q ] | ] eqn:E.
  1: injection H as H1 H2; subst; apply filter_of_eq; exact E.
  destruct (update_on tbl e) as [ [ [ [ ] ] ] | ]; [ discriminate | ].
  destruct (upsert_on tbl e) as [ [ [ [ ] ] ] | ]; discriminate.
Qed.

Lemma classify_write_update : forall tbl e x ka k new,
    classify_write tbl e = WUpdate x ka k new -> update_of e = Some (ELoc tbl, x, ka, k, new).
Proof.
  unfold classify_write; intros * H.
  destruct (cons_onto tbl e); try discriminate.
  destruct (snoc_onto tbl e); try discriminate.
  destruct (filter_of tbl e) as [ [ ] | ]; try discriminate.
  destruct (update_on tbl e) as [ [ [ [ x' ka' ] k' ] new' ] | ] eqn:E_u.
  2: destruct (upsert_on tbl e) as [ [ [ [ ] ] ] | ]; discriminate.
  injection H as <- <- <- <-. unfold update_on in E_u.
  destruct (update_of e) as [ [ [ [ [ l y ] ka'' ] k'' ] new'' ] | ] eqn:E; try discriminate.
  destruct l; try discriminate.
  lazymatch type of E_u with context [ String.eqb tbl ?t ] => destruct (String.eqb tbl t) eqn:E_t; try discriminate end.
  apply String.eqb_eq in E_t; subst. injection E_u as <- <- <- <-. reflexivity.
Qed.

Lemma classify_write_upsert : forall tbl e row x ka k,
    classify_write tbl e = WUpsert row x ka k ->
    exists t1 t2, e = EBinop OCons row
                        (flatmap_filter_list (ELoc tbl) x (EUnop ONot (EBinop OEq (EAccess (EVar x) ka) k)) x t1 t2)
                  /\ free_immut_in x k = false.
Proof.
  unfold classify_write; intros * H.
  destruct (cons_onto tbl e); try discriminate.
  destruct (snoc_onto tbl e); try discriminate.
  destruct (filter_of tbl e) as [ [ ] | ]; try discriminate.
  destruct (update_on tbl e) as [ [ [ [ ] ] ] | ]; try discriminate.
  destruct (upsert_on tbl e) as [ [ [ [ row' x' ] ka' ] k' ] | ] eqn:E; try discriminate.
  injection H as <- <- <- <-. unfold upsert_on in E.
  repeat (destruct_match_hyp; try discriminate).
  repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
  repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
  lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
  injection E as <- <- <- <-. eauto.
Qed.

Lemma fk_of_spec : forall row cond ref ref_attr attr,
    fk_of row cond = Some (ref, ref_attr, attr) ->
    exists c k, c <> k /\ row <> k /\ erase_annot cond = erase_annot (fk_cond_at ref ref_attr attr row c k).
Proof.
  unfold fk_of; intros * H.
  repeat lazymatch type of H with
    | (match ?y with _ => _ end) = _ => destruct y eqn:?; try discriminate
    end.
  lazymatch goal with
    E : (_ && _)%bool = true |- _ =>
      repeat rewrite Bool.andb_true_iff in E; destruct E as [ [ [ E1 E2 ] E3 ] E4 ]
  end.
  apply String.eqb_eq in E1; subst. apply Bool.negb_true_iff, String.eqb_neq in E2, E3.
  apply expr_eqb_true in E4. injection H as <- <- <-. eauto.
Qed.

Lemma nodupb_NoDup : forall l, nodupb l = true -> NoDup l.
Proof.
  induction l as [ | a l IH ]; cbn; intro H; [ constructor | ].
  apply andb_prop in H as [ H1 H2 ]. constructor; [ | auto ].
  intro H_in. apply Bool.negb_true_iff in H1.
  assert (existsb (String.eqb a) l = true)
    by (apply existsb_exists; exists a; split; [ exact H_in | apply String.eqb_refl ]).
  congruence.
Qed.

Lemma key_of_sound : forall row_ty tbl row cond attrs,
    key_of row_ty tbl row cond = Some attrs ->
    exists rt r2 t1 t2, row_ty = TRecord rt /\ cond = unique_cond_at tbl attrs row r2 t1 t2 /\ row <> r2
                        /\ NoDup attrs /\ Forall (fun a => In a (List.map fst rt)) attrs.
Proof.
  unfold key_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  injection H as <-. rewrite !Bool.andb_true_iff in *.
  repeat lazymatch goal with Hc : _ /\ _ |- _ => destruct Hc end.
  rewrite Bool.negb_true_iff in *.
  repeat lazymatch goal with
         | Hc : (_ =? _)%string = true |- _ => apply String.eqb_eq in Hc; subst
         | Hc : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in Hc; subst
         | Hc : expr_eqb _ _ = true |- _ => apply expr_eqb_true in Hc
         end.
  lazymatch goal with Hc : (_ =? _)%string = false |- _ => apply String.eqb_neq in Hc end.
  do 4 eexists; split; [ reflexivity | split ].
  1: unfold unique_cond_at; repeat f_equal; assumption.
  split; [ congruence | split; [ apply nodupb_NoDup; assumption | ] ].
  apply Forall_forall; intros a H_in.
  lazymatch goal with Hc : forallb _ _ = true |- _ => rewrite forallb_forall in Hc; apply Hc in H_in end.
  apply existsb_exists in H_in as [ a' [ H_in E5 ] ].
  apply String.eqb_eq in E5; subst; exact H_in.
Qed.

Lemma flat_map_nil_iff : forall A B (f : A -> list B) l,
    flat_map f l = nil <-> forall a, In a l -> f a = nil.
Proof.
  induction l as [ | a l IH ]; cbn; [ intuition | ].
  split.
  1:{ intros H. apply app_eq_nil in H as [ H1 H2 ]. intros b [ <- | H_b ]; [ exact H1 | apply IH; auto ]. }
  1:{ intros H. rewrite H by (left; reflexivity). apply IH. intros; apply H; right; assumption. }
Qed.

Lemma filter_nil_iff : forall A (f : A -> bool) l,
    filter f l = nil <-> forall a, In a l -> f a = false.
Proof.
  induction l as [ | a l IH ]; cbn; [ intuition | ].
  destruct (f a) eqn:E; split; intros H.
  1: discriminate.
  1: rewrite H in E by (left; reflexivity); discriminate.
  1: intros b [ <- | H_b ]; [ exact E | apply IH; auto ].
  1: apply IH; auto.
Qed.

(* An update of the one row with key K on ka keeps a key on keys if and only if
   no other row has the key the row is updated to *)
Lemma update_keys_iff : forall (keys : value -> value) ka K (g : value -> value) rows,
    NoDup (List.map keys rows) -> NoDup (List.map (row_key ka) rows) ->
    (forall r, In r rows -> row_key ka r = K ->
               forall v, In v rows -> keys v = keys (g r) -> row_key ka v = K)
    <-> NoDup (List.map keys (List.map (fun v => if value_eqb (row_key ka v) K then g v else v) rows)).
Proof.
  intros * H_nd H_ka.
  destruct (existsb (fun v => value_eqb (row_key ka v) K) rows) eqn:E.
  1:{ apply existsb_exists in E as (r & H_r & E_r). apply value_eqb_eq in E_r.
      set (rest := filter (fun v => negb (value_eqb (row_key ka v) K)) rows).
      assert (H_p : Permutation (List.map keys (List.map (fun v => if value_eqb (row_key ka v) K then g v else v) rows))
                      (keys (g r) :: List.map keys rest))
        by exact (Permutation_map keys (update_perm ka K g rows r H_ka H_r E_r)).
      split.
      1:{ intros H. eapply Permutation_NoDup; [ apply Permutation_sym, H_p | ].
          constructor; [ | apply NoDup_map_filter; exact H_nd ].
          intro H_in. apply in_map_iff in H_in as (v & E_v & H_v).
          apply filter_In in H_v as [ H_v E_k ].
          rewrite (H r H_r E_r v H_v E_v), value_eqb_refl in E_k. discriminate. }
      1:{ intros H r' H_r' E_r' v H_v E_v.
          assert (r' = r) as -> by (eapply NoDup_map_inj; [ exact H_ka | exact H_r' | exact H_r | congruence ]).
          destruct (value_eqb (row_key ka v) K) eqn:E_k; [ apply value_eqb_eq; exact E_k | exfalso ].
          apply (Permutation_NoDup H_p) in H. inversion H as [ | ? ? H_nin _ ]; subst.
          apply H_nin. rewrite <- E_v. apply in_map, filter_In. rewrite E_k. auto. } }
  1:{ assert (H_none : forall v, In v rows -> row_key ka v <> K).
      { intros v H_v E_v. apply Bool.not_true_iff_false in E. apply E, existsb_exists.
        exists v. rewrite E_v, value_eqb_refl. auto. }
      rewrite update_no_match by exact H_none. split; [ intros _; exact H_nd | ].
      intros _ r H_r E_r. exfalso. exact (H_none r H_r E_r). }
Qed.

Section WithMap.
  Notation value := (value).
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  (* The guard of a write e to ref for a foreign key from attr of tbl to ref_attr of ref *)
  Definition ref_guard (Gstore : tenv) (tbl attr ref ref_attr : string) (e : expr) : option expr :=
    match map.get Gstore tbl, map.get Gstore ref with
    | Some (TList (TRecord rt)), Some (TList (TRecord rt')) =>
        match classify_write ref e with
        | WCons _ | WSnoc _ => Some (EAtom (ABool true))
        | WFilter x (EUnop ONot (EBinop OEq (EAccess (EVar x') a) k)) =>
            match access_record rt attr, access_record rt' ref_attr with
            | Success (TOption t), Success t' =>
                if String.eqb x x' && String.eqb a ref_attr && type_eqb t t'
                   && negb (free_immut_in x k) && negb (free_immut_in pk_scan k)
                then Some (absent_guard tbl pk_scan attr (EUnop OSome k)) else None
            | _, _ => None
            end
        | WUpdate x _ _ new => if preserves [ref_attr] x new then Some (EAtom (ABool true)) else None
        | _ => None
        end
    | _, _ => None
    end.

  Definition cheap_for (ictx : list invariant) (Gstore : tenv) (e g : expr) (i : invariant) : option expr :=
    match i with
    | ConstraintInv tbl nil row cond =>
        if expr_eqb (erase_annot g) (erase_annot (inv_guard tbl e i)) then
          match map.get Gstore tbl with
          | Some (TList row_ty) => cheap_guard ictx row_ty tbl row cond e
          | _ => None
          end
        else
          match fk_of row cond with
          | Some (ref, ref_attr, attr) =>
              if negb (String.eqb ref tbl) && expr_eqb (erase_annot g) (erase_annot (inv_guard ref e i))
              then ref_guard Gstore tbl attr ref ref_attr e else None
          | None => None
          end
    | _ => None
    end.

  Fixpoint find_cheap (ictx : list invariant) (Gstore : tenv) (e g : expr) (is : list invariant) : option expr :=
    match is with
    | nil => None
    | i :: is =>
        match cheap_for ictx Gstore e g i with
        | Some g' => Some g'
        | None => find_cheap ictx Gstore e g is
        end
    end.

  Definition guard_rule (ictx : list invariant) (Gstore : tenv) (g : expr) : expr :=
    match g with
    | ELet e _ _ =>
        match find_cheap ictx Gstore e g ictx with
        | Some g' => g'
        | None => g
        end
    | _ => g
    end.

  Lemma find_cheap_spec : forall ictx Gstore e g is g',
      find_cheap ictx Gstore e g is = Some g' ->
      exists i, In i is /\ cheap_for ictx Gstore e g i = Some g'.
  Proof.
    induction is as [ | i is IH ]; cbn; intros g' H; [ discriminate | ].
    destruct (cheap_for ictx Gstore e g i) eqn:E.
    1: injection H as <-; eauto.
    1: apply IH in H as [ i' [ ? ? ] ]; eauto.
  Qed.

  Lemma cheap_for_spec : forall ictx Gstore e g i g',
      cheap_for ictx Gstore e g i = Some g' ->
      exists tbl row cond,
        i = ConstraintInv tbl nil row cond /\
          ((erase_annot g = erase_annot (inv_guard tbl e i) /\
              exists row_ty, map.get Gstore tbl = Some (TList row_ty) /\ cheap_guard ictx row_ty tbl row cond e = Some g')
           \/ exists ref ref_attr attr,
               fk_of row cond = Some (ref, ref_attr, attr) /\ ref <> tbl /\
                 erase_annot g = erase_annot (inv_guard ref e i) /\ ref_guard Gstore tbl attr ref ref_attr e = Some g').
  Proof.
    unfold cheap_for; intros * H.
    destruct i as [ tbl [ | ] row cond | ]; try discriminate.
    exists tbl, row, cond. split; [ reflexivity | ].
    destruct (expr_eqb (erase_annot g) _) eqn:E.
    1:{ apply expr_eqb_true in E. left. split; [ exact E | ].
        destruct (map.get Gstore tbl) as [ [] | ] eqn:E_t; try discriminate. eauto. }
    right. destruct (fk_of row cond) as [ [ [ ref ref_attr ] attr ] | ] eqn:E_fk; [ | discriminate ].
    destruct (negb _ && _) eqn:E_c; [ | discriminate ].
    apply Bool.andb_true_iff in E_c as [ E_r E_g ]. apply Bool.negb_true_iff, String.eqb_neq in E_r.
    apply expr_eqb_true in E_g. exists ref, ref_attr, attr. eauto.
  Qed.

  Lemma ref_guard_ref : forall Gstore tbl attr ref ref_attr e g',
      ref_guard Gstore tbl attr ref ref_attr e = Some g' ->
      exists rt rt', map.get Gstore tbl = Some (TList rt) /\ map.get Gstore ref = Some (TList rt')
                     /\ classify_write ref e <> WOther.
  Proof.
    unfold ref_guard; intros * H.
    repeat lazymatch type of H with
      | (match ?y with _ => _ end) = _ => destruct y eqn:?; try discriminate
      end.
    all: subst.
    all: do 2 eexists; split; [ reflexivity | split; [ reflexivity | congruence ] ].
  Qed.

  Lemma guard_ty_bool : forall (Gstore Genv : tenv) y tbl e x g2 row cond t,
      type_of Gstore Genv (ELet e x g2) t ->
      erase_annot (ELet e x g2) = erase_annot (inv_guard y e (ConstraintInv tbl nil row cond)) ->
      t = TBool /\ exists te, type_of Gstore Genv e te.
  Proof.
    intros * H H_er. cbn [inv_guard] in H_er.
    destruct g2; cbn [access_path erase_annot] in H_er; try discriminate H_er.
    lazymatch type of H with
    | type_of _ _ (ELet _ _ (EFold _ ?i _ _ _)) _ => destruct i; cbn [erase_annot] in H_er; try discriminate H_er
    end.
    lazymatch type of H with
    | type_of _ _ (ELet _ _ (EFold _ (EAtom ?a) _ _ _)) _ => destruct a; cbn [erase_atom] in H_er; try discriminate H_er
    end.
    inversion H; subst.
    lazymatch goal with H : type_of _ _ (EFold _ _ _ _ _) _ |- _ => inversion H; subst end.
    lazymatch goal with H : type_of _ _ (EAtom _) _ |- _ => inversion H; subst end.
    lazymatch goal with H : type_of_atom _ _ |- _ => inversion H; subst end.
    eauto.
  Qed.

  Lemma classify_write_ty : forall (Gstore Genv : tenv) tbl e te row_ty,
      map.get Gstore tbl = Some (TList row_ty) ->
      classify_write tbl e <> WOther ->
      type_of Gstore Genv e te -> te = TList row_ty.
  Proof.
    intros * H_tbl H_w H_e.
    destruct (classify_write tbl e) eqn:E; [ | | | | | congruence ].
    1:{ apply classify_write_cons in E; subst.
        inversion H_e; subst.
        lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ (ELoc _) _ |- _ => inversion H; subst end.
        congruence. }
    1:{ apply classify_write_snoc in E as [ t E ]; subst.
        inversion H_e; subst.
        lazymatch goal with H : type_of_binop OConcat _ _ _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ (ELoc _) _ |- _ => inversion H; subst end.
        congruence. }
    1:{ apply classify_write_filter in E as [ t1 [ t2 E ] ]; subst.
        inversion H_e; subst.
        lazymatch goal with H : type_of _ _ (ELoc _) _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst end.
        rewrite map.get_put_same in *. congruence. }
    1:{ apply classify_write_update in E.
        destruct (update_of_ty _ _ _ _ _ _ _ _ _ E H_e) as (rt & kt & -> & H_l & _).
        inversion H_l; subst. congruence. }
    1:{ apply classify_write_upsert in E as (t1 & t2 & E & _); subst.
        inversion H_e; subst.
        lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EFlatmap _ _ _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (ELoc _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EBinop OCons (EVar _) _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
        rewrite map.get_put_same in *. congruence. }
  Qed.

  Lemma classify_write_upsert_row_ty : forall (Gstore Genv : tenv) tbl e r x ka k t,
      classify_write tbl e = WUpsert r x ka k -> type_of Gstore Genv e (TList t) -> type_of Gstore Genv r t.
  Proof.
    intros * E H_e. apply classify_write_upsert in E as (t1 & t2 & E & _); subst.
    inversion H_e; subst.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst end.
    assumption.
  Qed.

  Lemma classify_write_row_ty : forall (Gstore Genv : tenv) tbl e r t,
      classify_write tbl e = WCons r \/ classify_write tbl e = WSnoc r ->
      type_of Gstore Genv e (TList t) -> type_of Gstore Genv r t.
  Proof.
    intros * [ E | E ] H_e.
    1:{ apply classify_write_cons in E; subst.
        inversion H_e; subst.
        lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst end.
        assumption. }
    1:{ apply classify_write_snoc in E as [ ta E ]; subst.
        inversion H_e; subst.
        lazymatch goal with H : type_of_binop OConcat _ _ _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst end.
        lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst end.
        assumption. }
  Qed.

  Lemma cheap_guard_not_other : forall ictx row_ty tbl row cond e g',
      cheap_guard ictx row_ty tbl row cond e = Some g' -> classify_write tbl e <> WOther.
  Proof.
    unfold cheap_guard; intros * H E. rewrite E in H. discriminate.
  Qed.

  Lemma tenv_wf_singleton : forall x t, type_wf t -> tenv_wf (map.put (map.empty : tenv) x t).
  Proof.
    intros x t H_t. apply tenv_wf_step; [ | exact H_t ].
    intros y ty H. rewrite map.get_empty in H. discriminate.
  Qed.

  Lemma interp_ELet_row : forall (Gstore : tenv) row row_ty cond r (store env : locals),
      tenv_wf Gstore -> type_wf row_ty ->
      type_of Gstore (map.put map.empty row row_ty) cond TBool ->
      locals_wf Gstore store -> type_of_value (interp_expr store env r) row_ty ->
      interp_expr store env (ELet r row cond)
      = interp_expr store (map.put map.empty row (interp_expr store env r)) cond.
  Proof.
    intros * H_Gs H_rt H_cond H_store H_v. rewrite interp_ELet.
    eapply interp_expr__locals_equiv.
    1: exact H_Gs.
    1: apply tenv_wf_singleton; exact H_rt.
    1: exact H_cond.
    1: exact H_store.
    1:{ apply locals_wf_step; [ | exact H_v ].
        intros y ty H. rewrite map.get_empty in H. discriminate. }
    1: apply locals_equiv_refl.
    1:{ intros y ty H. destruct (String.eqb y row) eqn:E; rewrite ?eqb_eq, ?eqb_neq in E; subst.
        1: rewrite !map.get_put_same; reflexivity.
        1: rewrite map.get_put_diff, map.get_empty in H by exact E; discriminate. }
  Qed.

  Lemma update_guard_ty : forall (Gstore Genv : tenv) tbl attrs x ka k new rt kat,
      tenv_wf Gstore -> tenv_wf Genv -> type_wf (TRecord rt) ->
      map.get Gstore tbl = Some (TList (TRecord rt)) ->
      Forall (fun a => In a (List.map fst rt)) attrs ->
      type_of Gstore (map.put Genv x (TRecord rt)) new (TRecord rt) ->
      access_record rt ka = Success kat -> type_of Gstore Genv k kat ->
      x <> pk_scan -> free_immut_in pk_scan new = false -> free_immut_in pk_scan k = false ->
      free_immut_in x k = false ->
      type_of Gstore Genv (update_guard tbl attrs x ka k new) TBool.
  Proof.
    intros * H_Gs H_Ge H_wf H_tbl HF H_new H_ka H_k H_x H_fn H_fk H_xk. unfold update_guard.
    assert (H_kx : type_of Gstore (map.put Genv x (TRecord rt)) k kat) by (apply not_free_immut_put_ty2; assumption).
    assert (H_ks : forall G, type_of Gstore G k kat -> type_of Gstore (map.put G pk_scan (TRecord rt)) k kat)
      by (intros; apply not_free_immut_put_ty2; assumption).
    apply TyEBinop with (t1 := TList (TRecord rt)) (t2 := TList (TRecord rt)); [ constructor | | ].
    2: constructor; constructor; exact H_wf.
    apply TyEFlatmap_List with (t1 := TRecord rt).
    1:{ apply TyEFlatmap_List with (t1 := TRecord rt); [ constructor; exact H_tbl | ].
        apply TyEIf.
        1: econstructor; [ constructor | econstructor; [ constructor; apply map.get_put_same | exact H_ka ] | exact H_kx ].
        1: econstructor; [ constructor | constructor; apply map.get_put_same | constructor; constructor; exact H_wf ].
        1: constructor; constructor; exact H_wf. }
    apply TyEFlatmap_List with (t1 := TRecord rt).
    1:{ apply TyEFlatmap_List with (t1 := TRecord rt); [ constructor; exact H_tbl | ].
        apply TyEIf.
        1:{ apply eq_on_attrs_ty with (rt := rt); [ exact HF | constructor; apply map.get_put_same | ].
            apply not_free_immut_put_ty2; assumption. }
        1: econstructor; [ constructor | constructor; apply map.get_put_same | constructor; constructor; exact H_wf ].
        1: constructor; constructor; exact H_wf. }
    apply TyEIf.
    1:{ econstructor; [ constructor | ].
        econstructor; [ constructor | econstructor; [ constructor; apply map.get_put_same | exact H_ka ] | ].
        apply H_ks, H_kx. }
    1: econstructor; [ constructor | constructor; apply map.get_put_same | constructor; constructor; exact H_wf ].
    1: constructor; constructor; exact H_wf.
  Qed.

  Lemma interp_update_guard_inner : forall tbl attrs x ka k new (store env : locals) rows r rcn,
      map.get store tbl = Some (VList rows) -> NoDup attrs ->
      x <> pk_scan -> free_immut_in pk_scan new = false -> free_immut_in pk_scan k = false ->
      free_immut_in x k = false ->
      Forall (fun v => exists rc, v = VRecord rc) rows ->
      interp_expr store (map.put env x r) new = VRecord rcn ->
      interp_expr store (map.put env x r)
        (flatmap_filter_list
           (flatmap_filter_list (ELoc tbl) pk_scan (eq_on_attrs attrs (EVar pk_scan) new) pk_scan None None)
           pk_scan (EUnop ONot (EBinop OEq (EAccess (EVar pk_scan) ka) k)) pk_scan None None)
      = VList (filter (fun v => negb (value_eqb (row_key ka v) (interp_expr store env k)))
                 (filter (fun v => value_eqb (row_keys attrs v) (row_keys attrs (VRecord rcn))) rows)).
  Proof.
    intros * E_tbl Hnd H_x H_fn H_fk H_xk H_rec E_n.
    rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key ka v)
                                                           (interp_expr store (map.put env x r) k))).
    2:{ intros v. rewrite interp_EUnop, interp_eq_key by exact H_fk. reflexivity. }
    rewrite interp_flatmap_filter_list, interp_ELoc. unfold get_local. rewrite E_tbl.
    rewrite <- (not_free_immut_put_sem k x store env r H_xk).
    do 2 f_equal. apply filter_ext_in. intros v H_v.
    rewrite Forall_forall in H_rec. destruct (H_rec v H_v) as [ rc -> ].
    rewrite (interp_eq_on_attrs_keys attrs store _ (EVar pk_scan) new rc rcn Hnd).
    1: reflexivity.
    1: rewrite interp_EVar; unfold get_local; rewrite map.get_put_same; reflexivity.
    1: rewrite <- not_free_immut_put_sem by exact H_fn; exact E_n.
  Qed.

  Lemma update_guard_iff : forall tbl attrs x ka k new (store env : locals) rows,
      map.get store tbl = Some (VList rows) -> NoDup attrs ->
      x <> pk_scan -> free_immut_in pk_scan new = false -> free_immut_in pk_scan k = false ->
      free_immut_in x k = false ->
      Forall (fun v => exists rc, v = VRecord rc) rows ->
      (forall r, In r rows -> exists rc, interp_expr store (map.put env x r) new = VRecord rc) ->
      interp_expr store env (update_guard tbl attrs x ka k new) = VBool true <->
        (forall r, In r rows -> row_key ka r = interp_expr store env k ->
                   forall v, In v rows ->
                             row_keys attrs v = row_keys attrs (interp_expr store (map.put env x r) new) ->
                             row_key ka v = interp_expr store env k).
  Proof.
    intros * E_tbl Hnd H_x H_fn H_fk H_xk H_rec H_nr. unfold update_guard.
    rewrite interp_EBinop, interp_EAtom, interp_EFlatmap_list.
    rewrite interp_filter_list with (g := fun v => value_eqb (row_key ka v) (interp_expr store env k))
      by (intros; apply interp_eq_key; exact H_xk).
    rewrite interp_ELoc. unfold get_local. rewrite E_tbl. cbn [interp_binop interp_atom].
    set (K := interp_expr store env k).
    set (body := flatmap_filter_list
                   (flatmap_filter_list (ELoc tbl) pk_scan (eq_on_attrs attrs (EVar pk_scan) new) pk_scan None None)
                   pk_scan (EUnop ONot (EBinop OEq (EAccess (EVar pk_scan) ka) k)) pk_scan None None).
    transitivity (flat_map (fun r => match interp_expr store (map.put env x r) body with
                                     | VList l2 => l2
                                     | _ => nil
                                     end) (filter (fun v => value_eqb (row_key ka v) K) rows) = nil).
    1:{ split; intros H.
        1: injection H as H; apply value_eqb_eq in H; injection H as H; exact H.
        1: rewrite H; reflexivity. }
    rewrite flat_map_nil_iff. split.
    1:{ intros H r H_r E_r v H_v E_v.
        destruct (H_nr r H_r) as [ rcn E_n ].
        specialize (H r ltac:(apply filter_In; split; [ exact H_r | rewrite E_r; apply value_eqb_refl ])).
        subst body. rewrite (interp_update_guard_inner tbl attrs x ka k new store env rows r rcn) in H by assumption.
        rewrite filter_nil_iff in H. rewrite E_n in E_v.
        destruct (value_eqb (row_key ka v) K) eqn:E_k; [ apply value_eqb_eq; exact E_k | ].
        specialize (H v ltac:(apply filter_In; split; [ exact H_v | rewrite E_v; apply value_eqb_refl ])).
        fold K in H. rewrite E_k in H. discriminate. }
    1:{ intros H r H_r'. apply filter_In in H_r' as [ H_r E_r ]. apply value_eqb_eq in E_r.
        destruct (H_nr r H_r) as [ rcn E_n ].
        subst body. rewrite (interp_update_guard_inner tbl attrs x ka k new store env rows r rcn) by assumption.
        apply filter_nil_iff. intros v H_v. apply filter_In in H_v as [ H_v E_v ]. apply value_eqb_eq in E_v.
        rewrite <- E_n in E_v. fold K. rewrite (H r H_r E_r v H_v E_v), value_eqb_refl. reflexivity. }
  Qed.

  Lemma is_key_on_sound : forall ictx row_ty tbl a (store : locals) l,
      is_key_on ictx row_ty tbl a = true -> holds_all store ictx -> map.get store tbl = Some (VList l) ->
      Forall (fun v => exists rc, v = VRecord rc) l -> NoDup (List.map (row_key a) l).
  Proof.
    intros * H_k H_h E_tbl H_rec. apply existsb_exists in H_k as (i & H_in & H_i).
    destruct i as [ tbl' [ | ] row cond | ]; try discriminate.
    apply Bool.andb_true_iff in H_i as [ E_t H_i ]. apply String.eqb_eq in E_t; subst tbl'.
    destruct (key_of row_ty tbl row cond) as [ [ | a' [ | ] ] | ] eqn:E_k; try discriminate.
    apply String.eqb_eq in H_i; subst a'.
    apply key_of_sound in E_k as (rt & r2 & t1 & t2 & -> & -> & H_ne & Hnd & _).
    pose proof (proj1 (Forall_forall _ _) H_h _ H_in) as H_inv.
    rewrite (unique_cond_holds_iff tbl [a] row r2 t1 t2 store l H_ne Hnd E_tbl H_rec) in H_inv.
    clear H_h H_in E_tbl. induction l as [ | v l IH ]; cbn [List.map] in *; [ constructor | ].
    inversion H_inv as [ | ? ? H_nin H_nd ]; subst. inversion H_rec as [ | ? ? [ rc -> ] H_rec' ]; subst.
    constructor; [ | apply IH; assumption ].
    intro H_in. apply H_nin. apply in_map_iff in H_in as (w & E_w & H_w).
    rewrite Forall_forall in H_rec'. destruct (H_rec' w H_w) as [ rcw -> ].
    replace (row_keys [a] (VRecord rc)) with (row_keys [a] (VRecord rcw)); [ apply in_map; exact H_w | ].
    apply row_keys_eq_iff; [ exact Hnd | ]. constructor; [ exact E_w | constructor ].
  Qed.

  Lemma preserves_sound : forall attrs x new (Gstore Genv : tenv) rt (store env : locals) rc rcn,
      preserves attrs x new = true -> type_of Gstore (map.put Genv x (TRecord rt)) new (TRecord rt) ->
      interp_expr store (map.put env x (VRecord rc)) new = VRecord rcn ->
      row_keys attrs (VRecord rc) = row_keys attrs (VRecord rcn).
  Proof.
    intros * H_p H_new E_n. cbn [row_keys]. do 2 f_equal. apply map_ext_in. intros a H_a. f_equal.
    unfold preserves in H_p. rewrite forallb_forall in H_p. specialize (H_p a H_a).
    destruct (field_at new [a]) as [ u | ] eqn:E_f; try discriminate.
    destruct u; try discriminate. destruct u; try discriminate.
    apply Bool.andb_true_iff in H_p as [ E1 E2 ]. apply String.eqb_eq in E1, E2. rewrite <- E1, <- E2 in E_f.
    pose proof (field_at_sound [a] new _ Gstore _ _ store (map.put env x (VRecord rc)) H_new E_f) as E_v.
    rewrite E_n in E_v. cbn [value_at interp_expr] in E_v. unfold get_local in E_v. rewrite map.get_put_same in E_v.
    destruct (access_record rcn a) eqn:E_a; try discriminate. injection E_v as E_v.
    apply access_record__record_proj in E_a. congruence.
  Qed.

  Lemma clears_sound : forall attr new (Gstore Genv : tenv) rt (store env : locals) rcn,
      clears attr new = true -> type_of Gstore Genv new (TRecord rt) ->
      interp_expr store env new = VRecord rcn -> row_key attr (VRecord rcn) = VOption None.
  Proof.
    unfold clears; intros * H_c H_new E_n.
    destruct (field_at new [attr]) as [ u | ] eqn:E_f; try discriminate.
    destruct u; try discriminate. destruct a; try discriminate.
    pose proof (field_at_sound [attr] new _ Gstore _ _ store env H_new E_f) as E_v.
    rewrite E_n in E_v. cbn [value_at interp_expr interp_atom] in E_v.
    destruct (access_record rcn attr) eqn:E_a; try discriminate. injection E_v as E_v.
    apply access_record__record_proj in E_a. cbn [row_key]. congruence.
  Qed.

  Lemma cheap_guard_ty : forall ictx (Gstore Genv : tenv) tbl row cond e g' row_ty,
      tenv_wf Gstore -> tenv_wf Genv -> map.get Gstore tbl = Some (TList row_ty) ->
      type_of Gstore (map.put map.empty row row_ty) cond TBool ->
      type_of Gstore Genv e (TList row_ty) ->
      cheap_guard ictx row_ty tbl row cond e = Some g' ->
      type_of Gstore Genv g' TBool.
  Proof.
    intros * H_Gs H_Ge H_tbl H_cond H_e H_c.
    assert (H_rt : type_wf row_ty)
      by (apply H_Gs in H_tbl; inversion H_tbl; assumption).
    unfold cheap_guard in H_c.
    destruct (classify_write tbl e) as [ r | r | x p | x ka k new | r x ka k | ] eqn:E_w; try discriminate.
    5:{ destruct (loc_in tbl cond).
        1:{ destruct (key_of row_ty tbl row cond); try discriminate.
            destruct (_ && _); try discriminate. injection H_c as <-. repeat constructor. }
        injection H_c as <-. econstructor; [ eapply classify_write_upsert_row_ty; eassumption | ].
        eapply type_of_strengthen; [ exact H_cond | apply map_incl_refl | ].
        apply (map_incl_step string_dec); apply map_incl_empty. }
    4:{ destruct (loc_in tbl cond).
        2:{ destruct (fk_of row cond) as [ [ [ ? ? ] attr ] | ]; [ | discriminate ].
            destruct (preserves [attr] x new || clears attr new); [ | discriminate ]. injection H_c as <-. repeat constructor. }
        destruct (key_of row_ty tbl row cond) as [ attrs | ] eqn:E_k; try discriminate.
        destruct (preserves attrs x new); [ injection H_c as <-; repeat constructor | ].
        destruct (is_key_on ictx row_ty tbl ka && _ && _ && _) eqn:E_f; try discriminate. injection H_c as <-.
        repeat (apply Bool.andb_true_iff in E_f as [ E_f ? ]).
        repeat match goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
        match goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
        apply key_of_sound in E_k as (rt & r2 & t1 & t2 & -> & _ & _ & _ & HF).
        apply classify_write_update in E_w.
        pose proof (update_of_spec _ _ _ _ _ _ E_w) as (? & _ & H_xk).
        destruct (update_of_ty _ _ _ _ _ _ _ _ _ E_w H_e) as (rt' & kat & E_t & H_l & H_new & H_ka & H_k).
        injection E_t as <-.
        eapply update_guard_ty; eauto. }
    3:{ destruct (loc_in tbl cond).
        1: destruct (key_of row_ty tbl row cond); cbn [option_map] in H_c; try discriminate.
        all: injection H_c as <-; repeat constructor. }
    all: assert (H_r : type_of Gstore Genv r row_ty)
      by (eapply classify_write_row_ty; [ first [ left; exact E_w | right; exact E_w ] | exact H_e ]).
    all: destruct (loc_in tbl cond).
    2,4: injection H_c as <-; econstructor; [ exact H_r | ];
         eapply type_of_strengthen; [ exact H_cond | apply map_incl_refl | ];
         apply (map_incl_step string_dec); apply map_incl_empty.
    all: destruct (key_of row_ty tbl row cond) as [ attrs | ] eqn:E_k; cbn [option_map] in H_c;
         try discriminate; injection H_c as <-;
         apply key_of_sound in E_k as (rt & r2 & t1 & t2 & -> & _ & _ & _ & HF);
         eapply unique_guard_let_ty; eauto.
  Qed.

  Lemma inv_holds_nil_iff : forall tbl row cond (store : locals) l,
      map.get store tbl = Some (VList l) ->
      inv_holds store (ConstraintInv tbl nil row cond)
      <-> Forall (fun r => interp_expr store (map.put map.empty row r) cond = VBool true) l.
  Proof.
    intros * E. cbn [inv_holds value_at]. rewrite E. reflexivity.
  Qed.

  Lemma row_only_holds_iff : forall tbl row cond (store : locals) rows,
      loc_in tbl cond = false ->
      inv_holds (map.put store tbl (VList rows)) (ConstraintInv tbl nil row cond)
      <-> Forall (fun r => interp_expr store (map.put map.empty row r) cond = VBool true) rows.
  Proof.
    intros * H_loc. rewrite inv_holds_nil_iff by apply map.get_put_same.
    split; apply Forall_impl; intros r H_r.
    1: rewrite loc_in_false_sem in H_r by exact H_loc; exact H_r.
    1: rewrite loc_in_false_sem by exact H_loc; exact H_r.
  Qed.

  Lemma interp_write : forall tbl e (store env : locals) l,
      map.get store tbl = Some (VList l) ->
      (forall r, classify_write tbl e = WCons r ->
                 interp_expr store env e = VList (interp_expr store env r :: l)) /\
      (forall r, classify_write tbl e = WSnoc r ->
                 interp_expr store env e = VList (l ++ [interp_expr store env r])) /\
      (forall x p, classify_write tbl e = WFilter x p ->
                   exists g, interp_expr store env e = VList (filter g l)) /\
      (forall r x ka k, classify_write tbl e = WUpsert r x ka k ->
                        interp_expr store env e
                        = VList (interp_expr store env r
                                   :: filter (fun v => negb (value_eqb (row_key ka v) (interp_expr store env k))) l)).
  Proof.
    intros * E_tbl. repeat split.
    1:{ intros r E. apply classify_write_cons in E; subst.
        cbn [interp_expr interp_binop]. unfold get_local. rewrite E_tbl. reflexivity. }
    1:{ intros r E. apply classify_write_snoc in E as [ t E ]; subst.
        cbn [interp_expr interp_binop interp_atom]. unfold get_local. rewrite E_tbl. reflexivity. }
    1:{ intros x p E. apply classify_write_filter in E as [ t1 [ t2 E ] ]; subst.
        rewrite interp_flatmap_filter_list.
        cbn [interp_expr]; unfold get_local; rewrite E_tbl.
        eexists; reflexivity. }
    1:{ intros r x ka k E. apply classify_write_upsert in E as (t1 & t2 & E & H_f); subst.
        rewrite interp_EBinop.
        rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key ka v) (interp_expr store env k))).
        2:{ intros v. rewrite interp_EUnop, interp_eq_key by exact H_f. reflexivity. }
        rewrite interp_ELoc. unfold get_local. rewrite E_tbl. reflexivity. }
  Qed.

  Lemma type_of_value_record : forall v rt,
      type_of_value v (TRecord rt) -> exists rv, v = VRecord rv.
  Proof.
    intros * H; inversion H; eauto.
  Qed.

  Lemma cheap_guard_iff : forall ictx (Gstore Genv : tenv) tbl row cond e g' row_ty (store env : locals),
      tenv_wf Gstore -> tenv_wf Genv -> map.get Gstore tbl = Some (TList row_ty) ->
      type_of Gstore (map.put map.empty row row_ty) cond TBool ->
      type_of Gstore Genv e (TList row_ty) ->
      cheap_guard ictx row_ty tbl row cond e = Some g' ->
      locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
      inv_holds store (ConstraintInv tbl nil row cond) ->
      interp_expr store env g' = VBool true <->
        inv_holds (map.put store tbl (interp_expr store env e)) (ConstraintInv tbl nil row cond).
  Proof.
    intros * H_Gs H_Ge H_tbl H_cond H_e H_c H_store H_env H_h H_inv.
    assert (H_rt : type_wf row_ty)
      by (apply H_Gs in H_tbl; inversion H_tbl; assumption).
    destruct (locals_wf_list Gstore store tbl row_ty H_store H_tbl) as [ l [ E_tbl H_l ] ].
    destruct (interp_write tbl e store env l E_tbl) as [ E_cons [ E_snoc [ E_filter E_upsert ] ] ].
    assert (H_rv : forall r, classify_write tbl e = WCons r \/ classify_write tbl e = WSnoc r ->
                             type_of_value (interp_expr store env r) row_ty)
      by (intros r H_r; eapply type_sound; [ eapply classify_write_row_ty; [ exact H_r | exact H_e ] | .. ];
          eauto).
    unfold cheap_guard in H_c.
    destruct (loc_in tbl cond) eqn:E_loc.
    (* a key *)
    1:{ destruct (key_of row_ty tbl row cond) as [ attrs | ] eqn:E_k;
          [ | destruct (classify_write tbl e); cbn [option_map] in H_c; discriminate ].
        apply key_of_sound in E_k as (rt & r2 & t1 & t2 & -> & -> & H_ne & Hnd & HF).
        pose proof (typed_rows_are_records _ _ H_l) as H_rec.
        rewrite (unique_cond_holds_iff tbl attrs row r2 t1 t2 store l H_ne Hnd E_tbl H_rec) in H_inv.
        destruct (classify_write tbl e) as [ r | r | x p | x ka k new | r x ka k | ] eqn:E_w;
          cbn [option_map] in H_c; try discriminate.
        5:{ destruct (existsb (String.eqb ka) attrs && keyed_by r ka k) eqn:E_c; try discriminate.
            injection H_c as <-. apply Bool.andb_true_iff in E_c as [ E_ka E_kb ].
            pose proof (classify_write_upsert_row_ty _ _ _ _ _ _ _ _ _ E_w H_e) as H_r.
            destruct (type_of_value_record _ _ (type_sound _ _ _ _ H_r H_Gs H_Ge _ _ H_store H_env)) as [ rv E_rv ].
            rewrite (E_upsert r x ka k eq_refl).
            rewrite (unique_cond_holds_iff tbl attrs row r2 t1 t2 _ _ H_ne Hnd (map.get_put_same _ _ _)
                       (Forall_cons _ (ex_intro _ rv E_rv) (Forall_filter _ _ _ l H_rec))).
            cbn [interp_expr interp_atom]. split; [ intros _ | reflexivity ].
            rewrite E_rv. cbn [List.map]. constructor; [ | apply NoDup_map_filter; exact H_inv ].
            intros H_in. apply in_map_iff in H_in as (v & E_v & H_v). apply filter_In in H_v as [ H_v E_k ].
            destruct (proj1 (Forall_forall _ _) H_rec v H_v) as [ rc -> ].
            apply row_keys_eq_iff in E_v; [ | exact Hnd ]. rewrite Forall_forall in E_v.
            apply existsb_exists in E_ka as (a & H_a & E_a). apply String.eqb_eq in E_a; subst a.
            specialize (E_v ka H_a).
            unfold keyed_by in E_kb. destruct (field_at r [ka]) as [ k' | ] eqn:E_f; try discriminate.
            apply expr_eqb_true in E_kb; subst k'.
            pose proof (field_at_sound [ka] r k Gstore Genv _ store env H_r E_f) as E_val.
            rewrite E_rv in E_val. cbn [value_at] in E_val.
            destruct (access_record rv ka) as [ w | ] eqn:E_a; try discriminate. injection E_val as E_val.
            apply access_record__record_proj in E_a.
            cbn [row_key] in E_k. rewrite E_v, E_a, E_val, value_eqb_refl in E_k. discriminate. }
        4:{ apply classify_write_update in E_w.
            pose proof (update_of_spec _ _ _ _ _ _ E_w) as (? & _ & H_xk).
            destruct (update_of_ty _ _ _ _ _ _ _ _ _ E_w H_e) as (rt' & kat & E_t & H_tl & H_new & H_ka & H_k).
            injection E_t as <-.
            set (g := fun v => interp_expr store (map.put env x v) new).
            set (K := interp_expr store env k).
            assert (H_nr : forall r, In r l -> exists rc, g r = VRecord rc).
            { intros r H_r. apply type_of_value_record with (rt := rt).
              eapply type_sound; [ exact H_new | exact H_Gs | | exact H_store | ].
              1: apply tenv_wf_step; [ exact H_Ge | exact H_rt ].
              apply locals_wf_step; [ exact H_env | exact (proj1 (Forall_forall _ _) H_l r H_r) ]. }
            assert (E_u : interp_expr store env e
                          = VList (List.map (fun v => if value_eqb (row_key ka v) K then g v else v) l)).
            { rewrite (interp_update_of _ _ _ _ _ _ store env E_w), interp_ELoc. unfold get_local.
              rewrite E_tbl. reflexivity. }
            assert (H_urec : Forall (fun v => exists rc, v = VRecord rc)
                               (List.map (fun v => if value_eqb (row_key ka v) K then g v else v) l)).
            { apply Forall_map, Forall_forall. intros v H_v.
              destruct (value_eqb _ _); [ destruct (H_nr v H_v) as [ rc E ]; eauto | ].
              exact (proj1 (Forall_forall _ _) H_rec v H_v). }
            rewrite E_u, (unique_cond_holds_iff tbl attrs row r2 t1 t2 _ _ H_ne Hnd (map.get_put_same _ _ _) H_urec).
            destruct (preserves attrs x new) eqn:E_p.
            1:{ injection H_c as <-. split; [ intros _ | reflexivity ].
                replace (List.map (row_keys attrs) (List.map (fun v => if value_eqb (row_key ka v) K then g v else v) l))
                  with (List.map (row_keys attrs) l); [ exact H_inv | ].
                rewrite map_map. apply map_ext_in. intros v H_v.
                destruct (value_eqb _ _); [ | reflexivity ].
                destruct (proj1 (Forall_forall _ _) H_rec v H_v) as [ rc -> ].
                destruct (H_nr (VRecord rc) H_v) as [ rcn E_n ]. rewrite E_n.
                eapply preserves_sound; eassumption. }
            destruct (is_key_on ictx (TRecord rt) tbl ka && _ && _ && _) eqn:E_f; try discriminate.
            injection H_c as <-.
            repeat (apply Bool.andb_true_iff in E_f as [ E_f ? ]).
            repeat match goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
            match goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
            pose proof (is_key_on_sound _ _ _ _ store l E_f H_h E_tbl H_rec) as H_kk.
            rewrite (update_guard_iff tbl attrs x ka k new store env l) by assumption.
            apply update_keys_iff; assumption. }
        all: injection H_c as <-.
        1:{ rewrite (E_cons r eq_refl).
            destruct (type_of_value_record _ _ (H_rv r (or_introl eq_refl))) as [ rv E_rv ].
            rewrite (unique_cond_holds_iff tbl attrs row r2 t1 t2 _ _ H_ne Hnd (map.get_put_same _ _ _)
                       (Forall_cons _ (ex_intro _ rv E_rv) H_rec)).
            rewrite (unique_guard_let_iff tbl attrs r store env l rv Hnd E_tbl E_rv H_rec).
            rewrite E_rv. cbn [List.map]. rewrite NoDup_cons_iff. tauto. }
        1:{ rewrite (E_snoc r eq_refl).
            destruct (type_of_value_record _ _ (H_rv r (or_intror eq_refl))) as [ rv E_rv ].
            assert (H_rec' : Forall (fun v => exists rc, v = VRecord rc) (l ++ [interp_expr store env r]))
              by (apply Forall_app; split; [ exact H_rec | constructor; eauto ]).
            rewrite (unique_cond_holds_iff tbl attrs row r2 t1 t2 _ _ H_ne Hnd (map.get_put_same _ _ _) H_rec').
            rewrite (unique_guard_let_iff tbl attrs r store env l rv Hnd E_tbl E_rv H_rec).
            rewrite E_rv, map_app. cbn [List.map].
            split.
            1:{ intro H_out. eapply Permutation_NoDup; [ apply Permutation_cons_append | ].
                constructor; assumption. }
            1:{ intro H_nd.
                assert (H_nd' : NoDup (row_keys attrs (VRecord rv) :: List.map (row_keys attrs) l))
                  by (eapply Permutation_NoDup; [ apply Permutation_sym, Permutation_cons_append | exact H_nd ]).
                inversion H_nd'; assumption. } }
        1:{ destruct (E_filter x p eq_refl) as [ gf E_f ]. rewrite E_f.
            rewrite (unique_cond_holds_iff tbl attrs row r2 t1 t2 _ _ H_ne Hnd (map.get_put_same _ _ _)
                       (Forall_filter _ _ gf l H_rec)).
            cbn [interp_expr interp_atom]. split; [ intros _ | reflexivity ].
            apply NoDup_map_filter; exact H_inv. } }
    (* a condition that does not read the table *)
    rewrite (inv_holds_nil_iff tbl row cond store l E_tbl) in H_inv.
    destruct (classify_write tbl e) as [ r | r | x p | x ka k new | r x ka k | ] eqn:E_w; try discriminate.
    4:{ destruct (fk_of row cond) as [ [ [ ref ref_attr ] attr ] | ] eqn:E_fk; [ | discriminate ].
        destruct (preserves [attr] x new || clears attr new) eqn:E_p; [ | discriminate ]. injection H_c as <-.
        apply fk_of_spec in E_fk as (c & kk & H_ck & H_rk & E_cond).
        apply classify_write_update in E_w.
        destruct (update_of_ty _ _ _ _ _ _ _ _ _ E_w H_e) as (rt & kat & E_t & H_tl & H_new & H_ka & H_k).
        injection E_t as ->.
        rewrite (interp_update_of _ _ _ _ _ _ store env E_w), interp_ELoc. unfold get_local. rewrite E_tbl.
        rewrite row_only_holds_iff by exact E_loc.
        rewrite interp_EAtom. cbn [interp_atom]. split; [ intros _ | reflexivity ].
        apply Forall_map, Forall_forall. intros v H_v.
        pose proof (proj1 (Forall_forall _ _) H_inv v H_v) as H_vi.
        cbv beta in H_vi |- *. destruct (value_eqb _ _); [ | exact H_vi ].
        rewrite <- (interp_erase_annot cond), E_cond, interp_erase_annot in H_vi |- *.
        destruct (type_of_value_record _ _ (proj1 (Forall_forall _ _) H_l v H_v)) as [ rc -> ].
        destruct (type_of_value_record (interp_expr store (map.put env x (VRecord rc)) new) rt) as [ rcn E_n ].
        1:{ eapply type_sound; [ exact H_new | exact H_Gs | | exact H_store | ].
            1: apply tenv_wf_step; [ exact H_Ge | exact H_rt ].
            apply locals_wf_step; [ exact H_env | exact (proj1 (Forall_forall _ _) H_l _ H_v) ]. }
        apply Bool.orb_true_iff in E_p as [ E_p | E_p ].
        2: rewrite E_n; apply fk_cond_none; exact (clears_sound attr new Gstore _ rt store _ rcn E_p H_new E_n).
        rewrite <- H_vi. apply fk_cond_row_key; [ exact H_rk | ].
        pose proof (preserves_sound [attr] x new Gstore Genv rt store env rc rcn E_p H_new E_n) as E_kk.
        apply row_keys_eq_iff in E_kk; [ | constructor; [ intros [] | constructor ] ].
        inversion E_kk; subst. rewrite E_n. cbn [row_key]. symmetry. assumption. }
    all: injection H_c as <-.
    1:{ rewrite (E_cons r eq_refl), row_only_holds_iff by exact E_loc.
        rewrite (interp_ELet_row Gstore row row_ty cond r store env H_Gs H_rt H_cond H_store
                   (H_rv r (or_introl eq_refl))).
        rewrite Forall_cons_iff. cbv beta. tauto. }
    1:{ rewrite (E_snoc r eq_refl), row_only_holds_iff by exact E_loc.
        rewrite (interp_ELet_row Gstore row row_ty cond r store env H_Gs H_rt H_cond H_store
                   (H_rv r (or_intror eq_refl))).
        rewrite Forall_app, Forall_cons_iff. cbv beta.
        split; [ intro; split; [ exact H_inv | split; [ assumption | constructor ] ] | tauto ]. }
    1:{ destruct (E_filter x p eq_refl) as [ gf E_f ]. rewrite E_f, row_only_holds_iff by exact E_loc.
        cbn [interp_expr interp_atom]. split; [ intros _ | reflexivity ].
        apply Forall_filter; exact H_inv. }
    1:{ rewrite (E_upsert r x ka k eq_refl), row_only_holds_iff by exact E_loc.
        pose proof (classify_write_upsert_row_ty _ _ _ _ _ _ _ _ _ E_w H_e) as H_r.
        rewrite (interp_ELet_row Gstore row row_ty cond r store env H_Gs H_rt H_cond H_store
                   (type_sound _ _ _ _ H_r H_Gs H_Ge _ _ H_store H_env)).
        rewrite Forall_cons_iff. cbv beta.
        split; [ intro; split; [ assumption | apply Forall_filter; exact H_inv ] | tauto ]. }
  Qed.


  Lemma filter_key_ty : forall (Gstore Genv : tenv) ref x ka k t1 t2 rt' t' te,
      map.get Gstore ref = Some (TList (TRecord rt')) -> access_record rt' ka = Success t' ->
      free_immut_in x k = false ->
      type_of Gstore Genv
        (flatmap_filter_list (ELoc ref) x (EUnop ONot (EBinop OEq (EAccess (EVar x) ka) k)) x t1 t2) te ->
      type_of Gstore Genv k t'.
  Proof.
    intros * H_ref H_a H_fr H_e.
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (ELoc _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EUnop ONot _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EBinop OEq _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OEq _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EAccess _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    rewrite map.get_put_same in *.
    lazymatch goal with H : type_of _ (map.put _ x _) k _ |- _ => apply (not_free_immut_put_ty _ _ _ _ _ _ H_fr) in H end.
    lazymatch goal with
      H : type_of _ _ k ?t |- _ => replace t' with t; [ exact H | ]
    end.
    assert (rt' = tl) by congruence. subst. congruence.
  Qed.

  Lemma ref_guard_ty : forall (Gstore Genv : tenv) tbl attr ref ref_attr e g' te,
      tenv_wf Gstore -> type_of Gstore Genv e te ->
      ref_guard Gstore tbl attr ref ref_attr e = Some g' -> type_of Gstore Genv g' TBool.
  Proof.
    intros * H_Gs H_e H_c. unfold ref_guard in H_c.
    repeat lazymatch type of H_c with
      | (match ?y with _ => _ end) = _ => destruct y eqn:?; try discriminate
      end.
    all: subst; injection H_c as <-.
    1,2: repeat constructor.
    2: repeat constructor.
    lazymatch goal with
      E : (_ && _)%bool = true |- _ =>
        repeat rewrite Bool.andb_true_iff in E; destruct E as [ [ [ [ E1 E2 ] E3 ] E4 ] E5 ]
    end.
    apply String.eqb_eq in E1, E2; subst. apply type_eqb_eq in E3; subst. apply Bool.negb_true_iff in E4, E5.
    lazymatch goal with E : classify_write ref e = WFilter _ _ |- _ => apply classify_write_filter in E as (t1 & t2 & ->) end.
    eapply absent_guard_ty.
    1: lazymatch goal with E : map.get Gstore tbl = Some ?t |- _ => pose proof (H_Gs _ _ E) as H_w; inversion H_w; eassumption end.
    1: eassumption.
    1: eassumption.
    1: eapply TyEUnop; [ apply TyOSome | eapply filter_key_ty; [ | | | exact H_e ]; eassumption ].
    1: cbn [free_immut_in]; exact E5.
  Qed.

  Lemma ref_guard_iff : forall (Gstore Genv : tenv) tbl row cond ref ref_attr attr e te g' (store env : locals),
      fk_of row cond = Some (ref, ref_attr, attr) -> ref <> tbl ->
      ref_guard Gstore tbl attr ref ref_attr e = Some g' ->
      tenv_wf Gstore -> tenv_wf Genv -> type_of Gstore Genv e te ->
      locals_wf Gstore store -> locals_wf Genv env -> inv_holds store (ConstraintInv tbl nil row cond) ->
      interp_expr store env g' = VBool true <->
        inv_holds (map.put store ref (interp_expr store env e)) (ConstraintInv tbl nil row cond).
  Proof.
    intros * H_fk H_ne H_c H_Gs H_Ge H_e H_store H_env H_inv.
    apply fk_of_spec in H_fk as (c & k & H_ck & H_rk & E_cond).
    assert (E_sem : forall (s : locals) v, interp_expr s (map.put map.empty row v) cond
                                           = interp_expr s (map.put map.empty row v) (fk_cond_at ref ref_attr attr row c k))
      by (intros; rewrite <- (interp_erase_annot cond), E_cond, interp_erase_annot; reflexivity).
    destruct (ref_guard_ref _ _ _ _ _ _ _ H_c) as (rt & rt' & H_tbl & H_ref & _).
    destruct (locals_wf_list Gstore store tbl rt H_store H_tbl) as [ l [ E_l _ ] ].
    destruct (locals_wf_list Gstore store ref rt' H_store H_ref) as [ cs [ E_cs H_cs ] ].
    rewrite (inv_holds_nil_iff tbl row cond store l E_l) in H_inv.
    rewrite (inv_holds_nil_iff tbl row cond _ l) by (rewrite map.get_put_diff by congruence; exact E_l).
    rewrite Forall_forall in H_inv |- *.
    destruct (interp_write ref e store env cs E_cs) as [ E_cons [ E_snoc _ ] ].
    unfold ref_guard in H_c.
    repeat lazymatch type of H_c with
      | (match ?y with _ => _ end) = _ => destruct y eqn:?; try discriminate
      end.
    all: subst; injection H_c as <-.
    1:{ lazymatch goal with E : classify_write ref e = WCons ?r |- _ => rewrite (E_cons r eq_refl) end.
        rewrite interp_EAtom. split; [ intros _ | reflexivity ].
        intros r H_r. specialize (H_inv r H_r). rewrite E_sem in H_inv |- *.
        rewrite (fk_cond_iff _ _ _ _ _ _ store cs) in H_inv by assumption.
        rewrite (fk_cond_iff _ _ _ _ _ _ _ (_ :: cs)) by first [ exact H_ck | apply map.get_put_same ].
        destruct H_inv as [ H | (j & H & E) ]; [ left; exact H | right; exists j; split; [ exact H | ] ].
        cbn [existsb]. rewrite E. apply Bool.orb_true_r. }
    1:{ lazymatch goal with E : classify_write ref e = WSnoc ?r |- _ => rewrite (E_snoc r eq_refl) end.
        rewrite interp_EAtom. split; [ intros _ | reflexivity ].
        intros r H_r. specialize (H_inv r H_r). rewrite E_sem in H_inv |- *.
        rewrite (fk_cond_iff _ _ _ _ _ _ store cs) in H_inv by assumption.
        rewrite (fk_cond_iff _ _ _ _ _ _ _ (cs ++ _)) by first [ exact H_ck | apply map.get_put_same ].
        destruct H_inv as [ H | (j & H & E) ]; [ left; exact H | right; exists j; split; [ exact H | ] ].
        rewrite existsb_app, E. reflexivity. }
    2:{ lazymatch goal with E : classify_write ref e = WUpdate _ _ _ _ |- _ => apply classify_write_update in E as E_u end.
        destruct (update_of_ty _ _ _ _ _ _ _ _ _ E_u H_e) as (rt'' & kat & _ & H_tl & H_new & _ & _).
        inversion H_tl; subst.
        lazymatch goal with H : map.get Gstore ref = Some (TList (TRecord rt'')) |- _ => rename H into H_rr end.
        assert (E_rt : rt' = TRecord rt'') by congruence. subst rt'.
        rewrite (interp_update_of _ _ _ _ _ _ store env E_u), interp_ELoc. unfold get_local. rewrite E_cs.
        rewrite interp_EAtom. split; [ intros _ | reflexivity ].
        intros r H_r. specialize (H_inv r H_r). rewrite E_sem in H_inv |- *.
        rewrite (fk_cond_iff _ _ _ _ _ _ store cs) in H_inv by assumption.
        rewrite (fk_cond_iff _ _ _ _ _ _ _ (List.map _ cs)) by first [ exact H_ck | apply map.get_put_same ].
        destruct H_inv as [ H | (j & H & E) ]; [ left; exact H | right; exists j; split; [ exact H | ] ].
        apply existsb_exists in E as (w & H_w & E_wj). apply existsb_exists.
        eexists; split; [ apply in_map; exact H_w | ]. cbv beta.
        lazymatch goal with |- value_eqb (row_key _ ?v) _ = true =>
          assert (E_key : row_key ref_attr v = row_key ref_attr w) end.
        2: rewrite E_key; exact E_wj.
        destruct (value_eqb (row_key ka w) (interp_expr store env k0)); [ | reflexivity ].
        rewrite Forall_forall in H_cs.
        destruct (type_of_value_record _ _ (H_cs w H_w)) as [ rc -> ].
        lazymatch goal with |- row_key _ (interp_expr ?s (map.put ?en ?x0 _) ?nw) = _ =>
          destruct (type_of_value_record (interp_expr s (map.put en x0 (VRecord rc)) nw) rt'') as [ rcn E_n ] end.
        1:{ eapply type_sound; [ exact H_new | exact H_Gs | | exact H_store | ].
            1: apply tenv_wf_step; [ exact H_Ge | apply H_Gs in H_rr; inversion H_rr; subst; assumption ].
            apply locals_wf_step; [ exact H_env | exact (H_cs _ H_w) ]. }
        lazymatch goal with Hp : preserves _ _ _ = true |- _ =>
          pose proof (preserves_sound _ _ _ Gstore Genv rt'' store env rc rcn Hp H_new E_n) as E_kk end.
        apply row_keys_eq_iff in E_kk; [ | constructor; [ intros [] | constructor ] ].
        inversion E_kk; subst. rewrite E_n. cbn [row_key]. symmetry. assumption. }
    lazymatch goal with
      E : (_ && _)%bool = true |- _ =>
        repeat rewrite Bool.andb_true_iff in E; destruct E as [ [ [ [ E1 E2 ] _ ] E4 ] E5 ]
    end.
    apply String.eqb_eq in E1, E2; subst. apply Bool.negb_true_iff in E4, E5.
    lazymatch goal with E : classify_write ref e = WFilter _ _ |- _ => apply classify_write_filter in E as (t1 & t2 & ->) end.
    lazymatch goal with
      |- context[EBinop OEq (EAccess (EVar ?x) ref_attr) ?k0] =>
        rewrite interp_filter_list with (g := fun v => negb (value_eqb (row_key ref_attr v) (interp_expr store env k0)));
        [ | intros v; rewrite interp_EUnop, interp_eq_key by exact E4; reflexivity ];
        set (K := interp_expr store env k0)
    end.
    rewrite interp_ELoc. unfold get_local. rewrite E_cs.
    rewrite (interp_absent_guard tbl pk_scan attr _ store env l) by (first [ exact E_l | cbn [free_immut_in]; exact E5 ]).
    rewrite interp_EUnop. cbn [interp_unop]. fold K.
    split.
    1:{ intros H_g r H_r. injection H_g as H_g. apply Bool.negb_true_iff in H_g.
        specialize (H_inv r H_r). rewrite E_sem in H_inv |- *.
        rewrite (fk_cond_iff _ _ _ _ _ _ store cs) in H_inv by assumption.
        rewrite (fk_cond_iff _ _ _ _ _ _ _ (filter _ cs)) by first [ exact H_ck | apply map.get_put_same ].
        destruct H_inv as [ H | (j & H & E) ]; [ left; exact H | right; exists j; split; [ exact H | ] ].
        apply existsb_exists in E as (w & H_w & E_w). apply existsb_exists. exists w. split; [ | exact E_w ].
        apply filter_In. split; [ exact H_w | ]. cbv beta. apply Bool.negb_true_iff.
        apply value_eqb_eq in E_w. rewrite E_w.
        destruct (value_eqb j K) eqn:E_j; [ exfalso | reflexivity ].
        apply value_eqb_eq in E_j. subst j.
        assert (H_ex : existsb (fun v => value_eqb (row_key attr v) (VOption (Some K))) l = true); [ | congruence ].
        apply existsb_exists. exists r. split; [ exact H_r | rewrite H; apply value_eqb_true_iff; congruence ]. }
    1:{ intros H_new. f_equal. apply Bool.negb_true_iff.
        destruct (existsb _ l) eqn:E; [ exfalso | reflexivity ].
        apply existsb_exists in E as (r & H_r & E_r). apply value_eqb_eq in E_r.
        specialize (H_new r H_r). rewrite E_sem in H_new.
        rewrite (fk_cond_iff _ _ _ _ _ _ _ (filter _ cs)) in H_new by first [ exact H_ck | apply map.get_put_same ].
        rewrite E_r in H_new. destruct H_new as [ H | (j & H & E) ]; [ discriminate | injection H as <- ].
        apply existsb_exists in E as (w & H_w & E_w). apply filter_In in H_w as [ _ H_w ].
        rewrite E_w in H_w. discriminate. }
  Qed.

  Lemma bool_value_eq : forall v1 v2,
      type_of_value v1 TBool -> type_of_value v2 TBool ->
      (v1 = VBool true <-> v2 = VBool true) -> v1 = v2.
  Proof.
    intros * H1 H2 H. inversion H1; inversion H2; subst.
    destruct b, b0; try reflexivity.
    1: discriminate (proj1 H eq_refl).
    1: discriminate (proj2 H eq_refl).
  Qed.

  Lemma find_cheap_correct : forall ictx (Gstore Genv : tenv) e x g2 g' t,
      tenv_wf Gstore -> tenv_wf Genv -> Forall (inv_wf Gstore) ictx ->
      type_of Gstore Genv (ELet e x g2) t -> find_cheap ictx Gstore e (ELet e x g2) ictx = Some g' ->
      type_of Gstore Genv g' t /\
        forall store env : locals,
          locals_wf Gstore store -> locals_wf Genv env -> holds_all store ictx ->
          interp_expr store env g' = interp_expr store env (ELet e x g2).
  Proof.
    intros * H_Gs H_Ge H_ictx H_g H_f.
    apply find_cheap_spec in H_f as [ i [ H_in H_i ] ].
    apply cheap_for_spec in H_i as (tbl & row & cond & -> & H_i).
    pose proof (proj1 (Forall_forall _ _) H_ictx _ H_in) as H_wf.
    destruct H_i as [ (E_g & row_ty & H_tbl & H_c) | (ref & ref_attr & attr & H_fk & H_ne & E_g & H_c) ].
    2:{ destruct (guard_ty_bool _ _ _ _ _ _ _ _ _ _ H_g E_g) as [ -> [ te H_e ] ].
        pose proof (ref_guard_ty Gstore Genv tbl attr ref ref_attr e g' te H_Gs H_e H_c) as H_g'.
        destruct (ref_guard_ref _ _ _ _ _ _ _ H_c) as (rt0 & rt & _ & H_ref & H_w).
        assert (te = TList rt) by (eapply classify_write_ty; eassumption). subst te.
        split; [ exact H_g' | ].
        intros store env H_store H_env H_h.
        assert (H_holds : inv_holds store (ConstraintInv tbl nil row cond))
          by (exact (proj1 (Forall_forall _ _) H_h _ H_in)).
        apply bool_value_eq.
        1: exact (type_sound Gstore Genv g' TBool H_g' H_Gs H_Ge store env H_store H_env).
        1: exact (type_sound Gstore Genv _ TBool H_g H_Gs H_Ge store env H_store H_env).
        rewrite (ref_guard_iff Gstore Genv tbl row cond ref ref_attr attr e (TList rt) g' store env); eauto.
        rewrite <- (interp_erase_annot (ELet e x g2) store env), E_g, interp_erase_annot.
        rewrite (inv_guard_iff Gstore Genv ref (TList rt) e _ store env); eauto.
        reflexivity. }
    assert (H_cond : type_of Gstore (map.put map.empty row row_ty) cond TBool).
    1:{ inversion H_wf; subst. cbn [type_at] in *.
        lazymatch goal with
        | H : map.get Gstore tbl = Some ?t, H' : Some ?t = Some (TList ?rt) |- _ =>
            rewrite H_tbl in H; injection H as <-; injection H' as <-
        end.
        assumption. }
    destruct (guard_ty_bool _ _ _ _ _ _ _ _ _ _ H_g E_g) as [ -> [ te H_e ] ].
    assert (te = TList row_ty)
      by (eapply classify_write_ty; [ exact H_tbl | eapply cheap_guard_not_other; eassumption | exact H_e ]).
    subst te.
    pose proof (cheap_guard_ty ictx Gstore Genv tbl row cond e g' row_ty H_Gs H_Ge H_tbl H_cond H_e H_c) as H_g'.
    split; [ exact H_g' | ].
    intros store env H_store H_env H_h.
    assert (H_holds : inv_holds store (ConstraintInv tbl nil row cond))
      by (exact (proj1 (Forall_forall _ _) H_h _ H_in)).
    apply bool_value_eq.
    1: exact (type_sound Gstore Genv g' TBool H_g' H_Gs H_Ge store env H_store H_env).
    1: exact (type_sound Gstore Genv _ TBool H_g H_Gs H_Ge store env H_store H_env).
    rewrite (cheap_guard_iff ictx Gstore Genv tbl row cond e g' row_ty store env); eauto.
    rewrite <- (interp_erase_annot (ELet e x g2) store env), E_g, interp_erase_annot.
    rewrite (inv_guard_iff Gstore Genv tbl (TList row_ty) e _ store env); eauto.
    reflexivity.
  Qed.

  Theorem guard_rule_sound : expr_rule_ictx_sound guard_rule.
  Proof.
    unfold expr_rule_ictx_sound; intros ictx Gstore H_Gs H_ictx. split.
    1:{ unfold preserve_ty; intros g t Genv _ H_Ge H_g. unfold guard_rule.
        destruct g; try exact H_g.
        lazymatch goal with
        | |- context[find_cheap ?i ?G ?e ?g ?is] => destruct (find_cheap i G e g is) eqn:E
        end; [ | exact H_g ].
        exact (proj1 (find_cheap_correct ictx Gstore Genv _ _ _ _ t H_Gs H_Ge H_ictx H_g E)). }
    1:{ intros store H_h. unfold preserve_sem; intros g t Genv env _ H_Ge H_g H_store H_env.
        unfold guard_rule.
        destruct g; try reflexivity.
        lazymatch goal with
        | |- context[find_cheap ?i ?G ?e ?g ?is] => destruct (find_cheap i G e g is) eqn:E
        end; [ | reflexivity ].
        exact (proj2 (find_cheap_correct ictx Gstore Genv _ _ _ _ t H_Gs H_Ge H_ictx H_g E)
                 store env H_store H_env H_h). }
  Qed.

  Corollary guard_rules_sound :
    pass_ictx_sound (locals := locals) (fun Gstore _ c => fold_command_with_ictx guard_rule (fun _ _ c => c) nil Gstore c).
  Proof.
    apply fold_command_with_ictx_sound; [ apply guard_rule_sound | apply id_cmd_rule_ictx_sound ].
  Qed.
End WithMap.
