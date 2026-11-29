Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.Utils fiat2.TransfSound
  fiat2.FlatmapForms.
Require Import coqutil.Map.Interface.
From Stdlib Require Import String List.
Local Open Scope bool_scope.

(* The rows of a bag equal to a key on an attribute and satisfying a further condition are the rows equal
   to the key, filtered by the condition, so that a lookup may serve the first filter:
   {| x | x <- b, x.a == k && q |}  ~>  {| x | x <- {| x | x <- b, x.a == k |}, q |} *)

Definition eq_conj_of (x : string) (p : expr) : option (expr * expr) :=
  match p with
  | EBinop OAnd (EBinop OEq (EAccess (EVar y) a) k) q =>
      if String.eqb x y && negb (free_immut_in x k) then Some (EBinop OEq (EAccess (EVar y) a) k, q) else None
  | _ => None
  end.

Definition split_and_of (e : expr) : option (expr * string * expr * expr * option type * option type) :=
  match e with
  | flatmap_filter_bag b x p x' t1 t2 =>
      if String.eqb x x' then
        match eq_conj_of x p with
        | Some (p1, q) => Some (b, x, p1, q, t1, t2)
        | None => None
        end
      else None
  | _ => None
  end.

Definition split_and_head (e : expr) : expr :=
  match split_and_of e with
  | Some (b, x, p1, q, t1, t2) => flatmap_filter_bag (flatmap_filter_bag b x p1 x t1 t2) x q x t1 t2
  | None => e
  end.

Lemma eq_conj_of_spec : forall x p p1 q, eq_conj_of x p = Some (p1, q) -> p = EBinop OAnd p1 q.
Proof.
  unfold eq_conj_of; intros * H.
  repeat (destruct_match_hyp; try discriminate). injection H as <- <-. reflexivity.
Qed.

Lemma split_and_of_spec : forall e b x p1 q t1 t2,
    split_and_of e = Some (b, x, p1, q, t1, t2) -> e = flatmap_filter_bag b x (EBinop OAnd p1 q) x t1 t2.
Proof.
  unfold split_and_of; intros * H.
  repeat (destruct_match_hyp; try discriminate).
  lazymatch goal with E : eq_conj_of _ _ = Some _ |- _ => apply eq_conj_of_spec in E; subst end.
  lazymatch goal with E : String.eqb _ _ = true |- _ => apply String.eqb_eq in E; subst end.
  injection H as <- <- <- <- <- <-. reflexivity.
Qed.

Lemma filter_filter_and : forall A (f g : A -> bool) l, filter g (filter f l) = filter (fun v => f v && g v) l.
Proof.
  induction l as [ | v l IH ]; cbn [filter]; [ reflexivity | ].
  destruct (f v); cbn [filter andb]; rewrite IH; reflexivity.
Qed.

Lemma as_bool_and : forall a b,
    match apply_bool_binop andb a b with VBool c => c | _ => false end =
      match a with VBool c => c | _ => false end && match b with VBool c => c | _ => false end.
Proof.
  intros [] []; cbn; try reflexivity; symmetry; apply Bool.andb_false_r.
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Theorem split_and_head_sound : expr_transf_sound (locals := locals) split_and_head.
  Proof.
    unfold expr_transf_sound, split_and_head; intros Gstore Genv e t H_Gs H_Ge H_e.
    destruct (split_and_of e) as [ [ [ [ [ [ b x ] p1 ] q ] t1 ] t2 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply split_and_of_spec in E; subst.
    split.
    1:{ inversion H_e; subst.
        lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EBinop OAnd _ _) _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of_binop OAnd _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EBinop OBagInsert _ (EVar x)) _ |- _ =>
          pose proof H as H_ins; inversion H; subst; clear H end.
        lazymatch goal with H : type_of_binop OBagInsert _ _ _ |- _ => inversion H; subst; clear H end.
        lazymatch goal with H : type_of _ _ (EVar x) _ |- _ => inversion H; subst; clear H end.
        rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => injection H as H; subst end.
        econstructor; [ econstructor; [ eassumption | econstructor; eassumption ] | econstructor; eassumption ]. }
    intros store env _ _.
    rewrite !interp_flatmap_filter_bag. destruct (interp_expr store env b); try reflexivity.
    rewrite list_to_bag_filter_list_to_bag, filter_filter_and. do 2 f_equal.
    apply filter_ext; intros v. cbn [interp_expr interp_binop]. symmetry; apply as_bool_and.
  Qed.
End WithMap.
