Require Import fiat2.Language fiat2.Interpret fiat2.Value fiat2.TypeSystem fiat2.TypeSound fiat2.Utils
  fiat2.TransfSound fiat2.Invariant fiat2.FlatmapForms fiat2.index.IndexInterface fiat2.index.IndexUtils
  fiat2.index.DictIndex fiat2.index.RangeIndex.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import String List Sorted Permutation ZArith Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.
Local Open Scope Z_scope.

Local Ltac get_var := repeat (rewrite map.get_put_diff by discriminate); apply map.get_put_same.

(* A grid index on a point of two integer attributes, as a spatial hash: from each cell of a square grid of
   side cs to the bag of the rows whose point lies in it, the cell of a point being its coordinates divided
   by cs, rounded down *)

Definition cell_at (gx gy : expr) : expr := ERecord [("cx", gx); ("cy", gy)].

Definition grid_key (ax ay : string) (cs : Z) (tup : string) : expr :=
  cell_at (EBinop ODiv (EAccess (EVar tup) ax) (EAtom (AInt cs))) (EBinop ODiv (EAccess (EVar tup) ay) (EAtom (AInt cs))).

Definition grid_body (ax ay : string) (cs : Z) : expr := key_body (grid_key ax ay cs "_tup") "_tup" "_acc" "_b" None.

Definition grid_fold (ax ay : string) (cs : Z) (l : expr) : expr :=
  EFold l (EAtom (AEmptyDict Unranged None)) "_tup" "_acc" (grid_body ax ay cs).

Definition cell_tl := [("cx", TInt); ("cy", TInt)].

Definition grid_ty (rt : list (string * type)) : type := dict_ty Unranged (TRecord cell_tl) rt.

Definition grid_idx_ty (t : type) : type :=
  match t with
  | TList (TRecord rt) => grid_ty rt
  | _ => TUnit
  end.

Definition int_attr (rt : list (string * type)) (a : string) : bool :=
  match access_record rt a with
  | Success TInt => true
  | _ => false
  end.

Definition tbl_has_point (ax ay : string) (t : type) : bool :=
  match t with
  | TList (TRecord rt) => int_attr rt ax && int_attr rt ay
  | _ => false
  end.

Definition grid_idx (ax ay : string) (cs : Z) : IndexInterface.index :=
  IndexInterface.mk "_h" (grid_fold ax ay cs (EVar "_h")) grid_idx_ty (tbl_has_point ax ay).

Definition grid_fold_of (e : expr) : option (string * string * Z * expr) :=
  match e with
  | EFold l _ _ _ (ETernop OInsert _ (ERecord [(_, EBinop ODiv (EAccess _ ax) (EAtom (AInt cs))); (_, EBinop ODiv (EAccess _ ay) _)]) _) =>
      if expr_eqb e (grid_fold ax ay cs l) then Some (ax, ay, cs, l) else None
  | _ => None
  end.

Definition grid_aux_of (ax ay : string) (cs : Z) (l : expr) (i : invariant) : option expr :=
  match i with
  | IndexInv tbl id_path aux_path h ti =>
      match grid_fold_of ti with
      | Some (ax', ay', cs', EVar h') =>
          if String.eqb ax ax' && String.eqb ay ay' && Z.eqb cs cs' && String.eqb h h'
             && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some (access_path (ELoc tbl) aux_path) else None
      | _ => None
      end
  | _ => None
  end.

(* The stored grid index of the rows l, if the context has one *)
Fixpoint grid_aux (ictx : list invariant) (ax ay : string) (cs : Z) (l : expr) : option expr :=
  match ictx with
  | nil => None
  | i :: ictx => match grid_aux_of ax ay cs l i with
                 | Some aux => Some aux
                 | None => grid_aux ictx ax ay cs l
                 end
  end.

Definition grid_read_head (ictx : list invariant) (e : expr) : expr :=
  match grid_fold_of e with
  | Some (ax, ay, cs, l) => match grid_aux ictx ax ay cs l with
                            | Some aux => aux
                            | None => e
                            end
  | None => e
  end.

(* Each row a delete drops taken out of its cell *)
Definition grid_remove_of (e : expr) : option (string * string * Z * expr * string * expr * option type * option type) :=
  match grid_fold_of e with
  | Some (ax, ay, cs, flatmap_filter_list l x (EUnop ONot p) x' t1 t2) =>
      if String.eqb x x' then Some (ax, ay, cs, l, x, p, t1, t2) else None
  | _ => None
  end.

Definition grid_remove_head (served : expr -> string -> expr -> bool) (e : expr) : expr :=
  match grid_remove_of e with
  | Some (ax, ay, cs, l, x, p, t1, t2) =>
      EFold (rows_where served l x p t1 t2) (grid_fold ax ay cs l) "_tup" "_acc" (key_remove_body (grid_key ax ay cs "_tup") "_tup" "_acc" "_b")
  | None => e
  end.

(* Each row an update changes taken out of its cell, and its new version put into its own *)
Definition grid_update_of (e : expr) : option (string * string * Z * expr * string * expr * expr * option type) :=
  match grid_fold_of e with
  | Some (ax, ay, cs, u) => match map_if_of u with
                            | Some (l, x, p, new, t) => Some (ax, ay, cs, l, x, p, new, t)
                            | None => None
                            end
  | None => None
  end.

Definition grid_update_head (served : expr -> string -> expr -> bool) (e : expr) : expr :=
  match grid_update_of e with
  | Some (ax, ay, cs, l, x, p, new, t) =>
      EFold (rows_where served l x p t t) (grid_fold ax ay cs l) "_tup" "_acc" (key_update_body (grid_key ax ay cs "_tup") x new)
  | None => e
  end.

(* The cell of a point of integer coordinates *)
Definition grid_cell (ax ay : string) (cs : Z) (v : value) : value :=
  VRecord [("cx", apply_int_binop Z.div (row_key ax v) (VInt cs)); ("cy", apply_int_binop Z.div (row_key ay v) (VInt cs))].

Lemma record_sort_cell : forall a b : value, record_sort [("cx", a); ("cy", b)] = [("cx", a); ("cy", b)].
Proof. reflexivity. Qed.

Lemma grid_fold_of_spec : forall e ax ay cs l, grid_fold_of e = Some (ax, ay, cs, l) -> e = grid_fold ax ay cs l.
Proof.
  unfold grid_fold_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <-. apply expr_eqb_true. assumption.
Qed.

Lemma grid_fold_of_grid_fold : forall ax ay cs l, grid_fold_of (grid_fold ax ay cs l) = Some (ax, ay, cs, l).
Proof.
  intros. unfold grid_fold_of, grid_fold, grid_body, key_body, grid_key, cell_at. rewrite expr_eqb_refl. reflexivity.
Qed.

Lemma grid_aux_spec : forall ictx ax ay cs l aux,
    grid_aux ictx ax ay cs l = Some aux ->
    exists tbl id_path aux_path h,
      In (IndexInv tbl id_path aux_path h (grid_fold ax ay cs (EVar h))) ictx /\
        l = access_path (ELoc tbl) id_path /\ aux = access_path (ELoc tbl) aux_path.
Proof.
  induction ictx as [ | i ictx IH ]; cbn [grid_aux]; intros * H; [ discriminate | ].
  destruct (grid_aux_of ax ay cs l i) eqn:E.
  1:{ injection H as <-. unfold grid_aux_of in E. destruct i; try discriminate.
      destruct (grid_fold_of to_idx) as [ [ [ [ ax' ay' ] cs' ] [ ] ] | ] eqn:E_f; try discriminate.
      destruct (_ && _) eqn:E_c; [ | discriminate ]. injection E as <-.
      repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
      repeat lazymatch goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst end.
      lazymatch goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst end.
      lazymatch goal with H : expr_eqb _ _ = true |- _ => apply expr_eqb_true in H; subst end.
      apply grid_fold_of_spec in E_f as ->. do 4 eexists; split; [ left; reflexivity | auto ]. }
  1:{ apply IH in H as (tbl & id_path & aux_path & h & H_in & H_rest).
      do 4 eexists; split; [ right; exact H_in | exact H_rest ]. }
Qed.

Lemma grid_remove_of_spec : forall e ax ay cs l x p t1 t2,
    grid_remove_of e = Some (ax, ay, cs, l, x, p, t1, t2) ->
    e = grid_fold ax ay cs (flatmap_filter_list l x (EUnop ONot p) x t1 t2).
Proof.
  unfold grid_remove_of; intros * H.
  destruct (grid_fold_of e) as [ [ [ [ ax' ay' ] cs' ] u ] | ] eqn:E; [ | discriminate ].
  repeat (destruct_match_hyp; try discriminate).
  rewrite String.eqb_eq in *. injection H as <- <- <- <- <- <- <- <-. subst. apply grid_fold_of_spec, E.
Qed.

Lemma grid_update_of_spec : forall e ax ay cs l x p new t,
    grid_update_of e = Some (ax, ay, cs, l, x, p, new, t) ->
    e = grid_fold ax ay cs (EFlatmap LikeList l x (EBinop OCons (EIf p new (EVar x)) (EAtom (ANil t)))) /\
      x <> "_tup" /\ x <> "_acc" /\ free_immut_in "_tup" new = false /\ free_immut_in "_acc" new = false.
Proof.
  unfold grid_update_of; intros * H.
  destruct (grid_fold_of e) as [ [ [ [ ax' ay' ] cs' ] u ] | ] eqn:E_f; [ | discriminate ].
  destruct (map_if_of u) as [ [ [ [ [ l' x' ] p' ] new' ] t' ] | ] eqn:E; [ | discriminate ].
  injection H as <- <- <- <- <- <- <- <-. apply map_if_of_spec in E as (-> & ?).
  apply grid_fold_of_spec in E_f. auto.
Qed.

(* The rows whose point is within distance r of (px, py), found as Leaflet's DistanceGrid finds them: with
   cells at least 2r wide, the disc lies in the 2x2 cells from the cell of (px - r, py - r), whose rows are
   rechecked *)
Definition sq (e : expr) : expr := EBinop OTimes e e.

Definition near_cond (x ax ay : string) (px py : expr) (r : Z) : expr :=
  EUnop ONot (EBinop OLess (sq (EAtom (AInt r)))
                (EBinop OPlus (sq (EBinop OMinus (EAccess (EVar x) ax) px)) (sq (EBinop OMinus (EAccess (EVar x) ay) py)))).

Definition near_of (e : expr) : option (expr * string * string * string * expr * expr * Z * option type * option type) :=
  match e with
  | flatmap_filter_bag (EUnop OBagOfList l) x p x' t1 t2 =>
      match p with
      | EUnop ONot (EBinop OLess (EBinop OTimes (EAtom (AInt r)) _)
                      (EBinop OPlus (EBinop OTimes (EBinop OMinus (EAccess _ ax) px) _)
                         (EBinop OTimes (EBinop OMinus (EAccess _ ay) py) _))) =>
          if String.eqb x x' && expr_eqb p (near_cond x ax ay px py r) && negb (free_immut_in x px)
             && negb (free_immut_in x py)
          then Some (l, x, ax, ay, px, py, r, t1, t2) else None
      | _ => None
      end
  | _ => None
  end.

Definition plus1 (e : expr) : expr := EBinop OPlus e (EAtom (AInt 1)).

Definition near_cells : expr :=
  EBinop OBagInsert
    (EBinop OBagInsert
       (EBinop OBagInsert (EBinop OBagInsert (EAtom (AEmptyBag None)) (cell_at (EVar "_gx") (EVar "_gy")))
          (cell_at (plus1 (EVar "_gx")) (EVar "_gy")))
       (cell_at (EVar "_gx") (plus1 (EVar "_gy"))))
    (cell_at (plus1 (EVar "_gx")) (plus1 (EVar "_gy"))).

Definition cell_bucket (d : expr) : expr :=
  EOptMatch (EBinop OLookup d (EVar "_c")) (EAtom (AEmptyBag None)) "_b" (EVar "_b").

Definition near_probe (ax ay : string) (cs : Z) (l : expr) (x : string) (px py : expr) (r : Z) (t1 t2 : option type) : expr :=
  ELet (EBinop ODiv (EBinop OMinus px (EAtom (AInt r))) (EAtom (AInt cs))) "_gx"
    (ELet (EBinop ODiv (EBinop OMinus py (EAtom (AInt r))) (EAtom (AInt cs))) "_gy"
       (flatmap_filter_bag (EFlatmap LikeBag near_cells "_c" (cell_bucket (grid_fold ax ay cs l)))
          x (near_cond x ax ay px py r) x t1 t2)).

Definition near_fresh (x : string) (l px py : expr) : bool :=
  forallb (fun y => negb (String.eqb y x) && negb (free_immut_in y l) && negb (free_immut_in y px) && negb (free_immut_in y py))
    ["_gx"; "_gy"; "_c"].

Definition near_ok (cs r : Z) : bool := Z.leb 0 r && Z.ltb 0 cs && Z.leb (2 * r) cs.

(* cs_of gives the side of the cells of a grid index on the point (ax, ay) of l, if there is one *)
Definition near_head (cs_of : string -> string -> expr -> option Z) (e : expr) : expr :=
  match near_of e with
  | Some (l, x, ax, ay, px, py, r, t1, t2) =>
      match cs_of ax ay l with
      | Some cs => if near_ok cs r && near_fresh x l px py then near_probe ax ay cs l x px py r t1 t2 else e
      | None => e
      end
  | None => e
  end.

Definition grid_cs_of (ax ay : string) (l : expr) (i : invariant) : option Z :=
  match i with
  | IndexInv tbl id_path _ h ti =>
      match grid_fold_of ti with
      | Some (ax', ay', cs, EVar h') =>
          if String.eqb ax ax' && String.eqb ay ay' && String.eqb h h' && expr_eqb l (access_path (ELoc tbl) id_path)
          then Some cs else None
      | _ => None
      end
  | _ => None
  end.

Fixpoint grid_cs (ictx : list invariant) (ax ay : string) (l : expr) : option Z :=
  match ictx with
  | nil => None
  | i :: ictx => match grid_cs_of ax ay l i with
                 | Some cs => Some cs
                 | None => grid_cs ictx ax ay l
                 end
  end.

Definition cell (a b : Z) : value := VRecord [("cx", VInt a); ("cy", VInt b)].

Lemma near_of_spec : forall e l x ax ay px py r t1 t2,
    near_of e = Some (l, x, ax, ay, px, py, r, t1, t2) ->
    e = flatmap_filter_bag (EUnop OBagOfList l) x (near_cond x ax ay px py r) x t1 t2 /\
      free_immut_in x px = false /\ free_immut_in x py = false.
Proof.
  unfold near_of; intros * H. repeat (destruct_match_hyp; try discriminate).
  injection H as <- <- <- <- <- <- <- <- <-. split_conds.
  lazymatch goal with H : _ = near_cond _ _ _ _ _ _ |- _ => rewrite H end. auto.
Qed.

Lemma near_cell : forall X PX r cs,
    (0 <= r -> 0 < cs -> 2 * r <= cs -> (X - PX) * (X - PX) <= r * r ->
     X / cs = (PX - r) / cs \/ X / cs = (PX - r) / cs + 1)%Z.
Proof.
  intros * H_r H_cs H_2r H_d.
  assert (H_in : PX - r <= X <= PX - r + 1 * cs) by nia.
  assert (H_lo : (PX - r) / cs <= X / cs) by (apply Z.div_le_mono; lia).
  assert (H_hi : X / cs <= (PX - r + 1 * cs) / cs) by (apply Z.div_le_mono; lia).
  rewrite Z.div_add in H_hi by lia. lia.
Qed.

Lemma filter_app_disj : forall A (f h : A -> bool) l,
    (forall v, f v = true -> h v = false) -> Permutation (filter f l ++ filter h l) (filter (fun v => f v || h v) l).
Proof.
  intros * H. induction l as [ | v l IH ]; cbn [filter app]; [ constructor | ].
  destruct (f v) eqn:E_f, (h v) eqn:E_h; cbn [orb app].
  1: rewrite (H v E_f) in E_h; discriminate.
  1: apply perm_skip, IH.
  1: eapply perm_trans; [ apply Permutation_sym, Permutation_middle | apply perm_skip, IH ].
  1: exact IH.
Qed.

Lemma filter_false : forall A (l : list A), filter (fun _ => false) l = nil.
Proof. induction l; auto. Qed.

Lemma flat_map_buckets : forall (kf : value -> value) rows C,
    NoDup C ->
    Permutation (flat_map (fun c => filter (fun v => value_eqb (kf v) c) rows) C)
      (filter (fun v => existsb (value_eqb (kf v)) C) rows).
Proof.
  intros kf rows. induction C as [ | c C IH ]; intros H_nd; cbn [flat_map existsb].
  1: rewrite filter_false; constructor.
  inversion H_nd as [ | ? ? H_c H_nd' ]; subst.
  eapply perm_trans; [ apply Permutation_app_head, IH, H_nd' | ].
  apply filter_app_disj. intros v E. apply value_eqb_eq in E; subst c.
  apply Bool.not_true_iff_false. intros E. apply existsb_exists in E as (c & H_in & E).
  apply value_eqb_eq in E. subst. exact (H_c H_in).
Qed.

Lemma filter_filter_impl : forall A (g h : A -> bool) l,
    (forall v, In v l -> g v = true -> h v = true) -> filter g (filter h l) = filter g l.
Proof.
  intros * H. induction l as [ | v l IH ]; cbn [filter]; [ reflexivity | ].
  destruct (h v) eqn:E_h; cbn [filter].
  1: destruct (g v); rewrite IH by (intros; apply H; auto using in_cons); reflexivity.
  destruct (g v) eqn:E_g; [ rewrite (H v (or_introl eq_refl) E_g) in E_h; discriminate | ].
  apply IH. intros; apply H; auto using in_cons.
Qed.

Lemma flat_map_Permutation_pointwise : forall A B (f g : A -> list B) l,
    (forall a, Permutation (f a) (g a)) -> Permutation (flat_map f l) (flat_map g l).
Proof.
  intros * H. induction l as [ | a l IH ]; cbn [flat_map]; [ constructor | apply Permutation_app; auto ].
Qed.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Lemma cell_at_ty : forall (Gstore Genv : tenv) gx gy,
      type_of Gstore Genv gx TInt -> type_of Gstore Genv gy TInt -> type_of Gstore Genv (cell_at gx gy) (TRecord cell_tl).
  Proof.
    intros * H_x H_y. apply TyERecord with (tl := cell_tl); [ reflexivity | | apply Permutation_refl | | repeat constructor ].
    1: repeat constructor; assumption.
    1: repeat constructor; cbn; intuition discriminate.
  Qed.

  Lemma cell_at_ty_inv : forall (Gstore Genv : tenv) gx gy t,
      type_of Gstore Genv (cell_at gx gy) t ->
      exists t1 t2, t = TRecord [("cx", t1); ("cy", t2)] /\ type_of Gstore Genv gx t1 /\ type_of Gstore Genv gy t2.
  Proof.
    intros * H. inversion H; subst.
    lazymatch goal with
    | H : List.map fst _ = List.map fst ?tl |- _ =>
        destruct tl as [ | [ n1 t1 ] [ | [ n2 t2 ] [ | ] ] ]; cbn in H; try discriminate; injection H as <- <-
    end.
    lazymatch goal with H : Forall2 _ _ _ |- _ => cbn in H; inversion H as [ | ? ? ? ? H_x H_F' ]; subst; clear H end.
    inversion H_F' as [ | ? ? ? ? H_y _ ]; subst.
    lazymatch goal with H : Permutation _ _ |- _ => apply Permutation_length_2_inv in H as [ -> | -> ] end.
    1: exists t1, t2; auto.
    lazymatch goal with H : StronglySorted _ _ |- _ => inversion H as [ | ? ? _ H_f ]; subst end.
    inversion H_f; subst. discriminate.
  Qed.

  Lemma grid_key_ty : forall (Gstore G : tenv) ax ay cs tup rt,
      map.get G tup = Some (TRecord rt) -> int_attr rt ax = true -> int_attr rt ay = true ->
      type_of Gstore G (grid_key ax ay cs tup) (TRecord cell_tl).
  Proof.
    unfold int_attr; intros * H_tup H_ax H_ay. apply cell_at_ty.
    all: apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | repeat constructor ].
    1: destruct (access_record rt ax) as [ [ ] | ] eqn:E; try discriminate.
    2: destruct (access_record rt ay) as [ [ ] | ] eqn:E; try discriminate.
    all: apply TyEAccess with (tl := rt); [ constructor; exact H_tup | exact E ].
  Qed.

  Lemma interp_grid_key : forall ax ay cs tup (store env : locals) v,
      map.get env tup = Some v -> interp_expr store env (grid_key ax ay cs tup) = grid_cell ax ay cs v.
  Proof.
    intros * H. unfold grid_key, cell_at. cbn [interp_expr List.map]. rewrite record_sort_cell.
    unfold get_local. rewrite H. reflexivity.
  Qed.

  Lemma grid_fold_ty : forall (Gstore Genv : tenv) ax ay cs l rt,
      type_wf (TRecord rt) -> int_attr rt ax = true -> int_attr rt ay = true ->
      type_of Gstore Genv l (TList (TRecord rt)) -> type_of Gstore Genv (grid_fold ax ay cs l) (grid_ty rt).
  Proof.
    unfold grid_fold, grid_body, grid_ty, dict_ty; intros * H_wf H_ax H_ay H_l.
    assert (H_cwf : type_wf (TRecord cell_tl)) by (constructor; repeat constructor; cbn; intuition discriminate).
    econstructor; [ exact H_l | constructor; constructor; [ exact H_cwf | constructor; exact H_wf ] | ].
    apply key_body_ty; [ exact H_wf | | get_var | apply map.get_put_same ].
    eapply grid_key_ty; [ get_var | exact H_ax | exact H_ay ].
  Qed.

  Lemma grid_fold_ty_inv : forall (Gstore Genv : tenv) ax ay cs l t,
      type_of Gstore Genv (grid_fold ax ay cs l) t ->
      exists rt, type_of Gstore Genv l (TList (TRecord rt)) /\ t = grid_ty rt /\
                   int_attr rt ax = true /\ int_attr rt ay = true.
  Proof.
    intros * H. unfold grid_fold, grid_body, key_body in H. inversion H; subst.
    lazymatch goal with H : type_of _ _ (ETernop OInsert _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_ternop OInsert _ _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EAtom (AEmptyDict _ _)) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_atom (AEmptyDict _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (grid_key _ _ _ _) _ |- _ => apply cell_at_ty_inv in H as (t1' & t2' & -> & H_gx & H_gy) end.
    lazymatch goal with H : type_of _ _ (EBinop OBagInsert _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OBagInsert _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar "_tup") _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get _ "_tup" = Some _ |- _ => rewrite map.get_put_diff, map.get_put_same in H by discriminate; injection H as -> end.
    inversion H_gx; subst. inversion H_gy; subst.
    repeat lazymatch goal with H : type_of_binop ODiv _ _ _ |- _ => inversion H; subst; clear H end.
    fold cell_tl.
    repeat lazymatch goal with H : type_of _ _ (EAccess _ _) _ |- _ => inversion H; subst; clear H end.
    repeat lazymatch goal with H : type_of _ _ (EVar _) _ |- _ => inversion H; subst; clear H end.
    repeat lazymatch goal with
      | H : map.get (map.put (map.put _ "_tup" _) "_acc" _) "_tup" = Some _ |- _ =>
          rewrite map.get_put_diff, map.get_put_same in H by discriminate
      end.
    repeat lazymatch goal with H : Some _ = Some _ |- _ => injection H as H; subst end.
    eexists; split; [ eassumption | split; [ reflexivity | ] ].
    unfold int_attr. split; lazymatch goal with |- match access_record ?r ?a with _ => _ end = _ =>
                                lazymatch goal with H : access_record r a = _ |- _ => rewrite H; reflexivity end end.
  Qed.

  #[global] Instance grid_idx_ok (ax ay : string) (cs : Z) : ok (grid_idx ax ay cs).
  Proof.
    constructor. cbn [IndexInterface.hole IndexInterface.to_idx IndexInterface.idx_ty IndexInterface.is_tbl_ty grid_idx].
    intros t H_wf H_is.
    destruct t as [ | | | | | t | | | | ]; try discriminate.
    destruct t as [ | | | | | | rt | | | ]; try discriminate.
    cbn [tbl_has_point] in H_is. apply Bool.andb_true_iff in H_is as [ H_ax H_ay ].
    inversion H_wf; subst. cbn [grid_idx_ty].
    apply grid_fold_ty; try assumption. constructor. apply map.get_put_same.
  Qed.

  Lemma interp_grid_fold : forall ax ay cs l (store env : locals),
      interp_expr store env (grid_fold ax ay cs l) = dict_of (grid_cell ax ay cs) (interp_expr store env l).
  Proof.
    intros. unfold grid_fold. rewrite interp_EFold. destruct (interp_expr store env l); try reflexivity. cbn [dict_of].
    change (interp_expr store env (EAtom (AEmptyDict Unranged None))) with (VDict nil).
    apply fold_right_ext; intros v a. apply interp_key_body; [ get_var | get_var | ].
    apply interp_grid_key. get_var.
  Qed.

  Lemma grid_aux_correct : forall (Gstore Genv : tenv) ictx ax ay cs l aux t,
      Forall (inv_wf Gstore) ictx -> grid_aux ictx ax ay cs l = Some aux ->
      type_of Gstore Genv (grid_fold ax ay cs l) t ->
      type_of Gstore Genv aux t /\
        forall (store env : locals), holds_all store ictx -> interp_expr store env aux = interp_expr store env (grid_fold ax ay cs l).
  Proof.
    intros * H_ictx H_aux H_e.
    apply grid_aux_spec in H_aux as (tbl & id_path & aux_path & h & H_in & -> & ->).
    destruct (grid_fold_ty_inv _ _ _ _ _ _ _ H_e) as (rt & H_l & -> & _).
    split.
    1:{ rewrite Forall_forall in H_ictx.
        destruct (index_inv_ty _ _ _ _ _ _ _ _ (H_ictx _ H_in) H_l) as (t_aux & H_aux & H_t).
        destruct (grid_fold_ty_inv _ _ _ _ _ _ _ H_t) as (rt' & H_h & -> & _).
        inversion H_h; subst. rewrite map.get_put_same in *.
        lazymatch goal with H : Some _ = Some _ |- _ => injection H as <- end. exact H_aux. }
    1:{ intros store env H_h. unfold holds_all in H_h. rewrite Forall_forall in H_h.
        rewrite (index_inv_sem _ _ _ _ _ _ _ (H_h _ H_in)), !interp_grid_fold.
        cbn [interp_expr]. unfold get_local. rewrite map.get_put_same. reflexivity. }
  Qed.

  Definition grid_read_rule (ictx : list invariant) (_ : tenv) : expr -> expr := grid_read_head ictx.

  Theorem grid_read_rule_sound : expr_rule_ictx_sound (locals := locals) grid_read_rule.
  Proof.
    unfold expr_rule_ictx_sound, preserve_ty, preserve_sem, grid_read_rule, grid_read_head.
    intros ictx Gstore H_Gs H_ictx. split.
    1:{ intros e t Genv _ H_Ge H_e.
        destruct (grid_fold_of e) as [ [ [ [ ax ay ] cs ] l ] | ] eqn:E_f; [ | exact H_e ].
        destruct (grid_aux ictx ax ay cs l) as [ aux | ] eqn:E_aux; [ | exact H_e ].
        apply grid_fold_of_spec in E_f as ->.
        eapply grid_aux_correct in E_aux as [ H_aux _ ]; eassumption. }
    1:{ intros store H_h e t Genv env _ H_Ge H_e H_str H_env.
        destruct (grid_fold_of e) as [ [ [ [ ax ay ] cs ] l ] | ] eqn:E_f; [ | reflexivity ].
        destruct (grid_aux ictx ax ay cs l) as [ aux | ] eqn:E_aux; [ | reflexivity ].
        apply grid_fold_of_spec in E_f as ->.
        eapply grid_aux_correct in E_aux as [ _ E ]; [ apply E; exact H_h | eassumption | eassumption ]. }
  Qed.
  Lemma grid_key_sem : forall ax ay cs (store env : locals) v,
      map.get env "_tup" = Some v -> interp_expr store env (grid_key ax ay cs "_tup") = grid_cell ax ay cs v.
  Proof. intros. apply interp_grid_key. assumption. Qed.

  Theorem grid_remove_head_sound : forall served, expr_rule_sound (locals := locals) (grid_remove_head served).
  Proof.
    unfold expr_rule_sound, grid_remove_head; intros served Gstore Genv e t H_Gs H_Ge H_e.
    destruct (grid_remove_of e) as [ [ [ [ [ [ [ [ ax ay ] cs ] l ] x ] p ] t1 ] t2 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply grid_remove_of_spec in E as ->.
    destruct (grid_fold_ty_inv _ _ _ _ _ _ _ H_e) as (rt & H_F & -> & H_ax & H_ay).
    pose proof H_F as H_F'. apply filter_ty_inv in H_F' as (tr & E_tr & H_l & H_np).
    injection E_tr as <-.
    inversion H_np; subst.
    lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ p _ |- _ => rename H into H_p end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFold with (t1 := TRecord rt).
        1:{ apply rows_where_ty. eapply filter_cond_ty; [ exact H_F | ]. intros tr H. inversion H; subst.
            lazymatch goal with H : type_of_unop ONot _ _ |- _ => inversion H; subst; clear H end. assumption. }
        1: apply grid_fold_ty; assumption.
        apply key_remove_body_ty; try assumption; try discriminate.
        1: intros G H_G; eapply grid_key_ty; eassumption.
        1: get_var.
        1: apply map.get_put_same. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        destruct (interp_cond_in _ _ store env x p (TRecord rt) vs H_Gs H_Ge ltac:(assumption) H_str H_env H_p
                    ltac:(assumption)) as (g & H_g).
        rewrite interp_grid_fold.
        rewrite (interp_filter_list_in _ _ _ _ _ _ _ (fun v => negb (g v)) vs E_l).
        2:{ intros v H_in. cbn [interp_expr]. rewrite H_g by exact H_in. reflexivity. }
        destruct (interp_rows_where served _ _ _ _ _ t1 t2 _ _ E_l H_g) as (rs & E_rs & H_rs).
        rewrite interp_EFold, E_rs, interp_grid_fold, E_l.
        rewrite <- (fold_dict_remove_filter _ _ _ _ H_rs). apply fold_right_ext; intros v a.
        apply interp_key_remove_body; try discriminate.
        1: get_var.
        1: apply map.get_put_same.
        1: intros env' H; apply interp_grid_key, H. }
  Qed.

  Theorem grid_update_head_sound : forall served, expr_rule_sound (locals := locals) (grid_update_head served).
  Proof.
    unfold expr_rule_sound, grid_update_head; intros served Gstore Genv e t H_Gs H_Ge H_e.
    destruct (grid_update_of e) as [ [ [ [ [ [ [ [ ax ay ] cs ] l ] x ] p ] new ] t0 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    apply grid_update_of_spec in E as (-> & H_xt & H_xa & H_ft & H_fa).
    destruct (grid_fold_ty_inv _ _ _ _ _ _ _ H_e) as (rt & H_F & -> & H_ax & H_ay).
    inversion H_F; subst.
    lazymatch goal with H : type_of _ _ (EBinop OCons _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_binop OCons _ _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ (EVar x) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : map.get (map.put _ x _) x = _ |- _ => rewrite map.get_put_same in H; injection H as -> end.
    lazymatch goal with H : type_of _ _ l _ |- _ => rename H into H_l end.
    lazymatch goal with H : type_of _ _ p _ |- _ => rename H into H_p end.
    lazymatch goal with H : type_of _ _ new _ |- _ => rename H into H_new end.
    lazymatch goal with H : type_of _ _ (EAtom (ANil t0)) _ |- _ => rename H into H_nil end.
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    split.
    1:{ apply TyEFold with (t1 := TRecord rt).
        1:{ apply rows_where_ty. apply TyEFlatmap_List with (t1 := TRecord rt); [ exact H_l | ].
            apply TyEIf; [ exact H_p | | exact H_nil ].
            apply TyEBinop with (t1 := TRecord rt) (t2 := TList (TRecord rt));
              [ constructor | constructor; apply map.get_put_same | exact H_nil ]. }
        1: apply grid_fold_ty; assumption.
        unfold key_update_body. set (G2 := map.put (map.put Genv "_tup" (TRecord rt)) "_acc" (grid_ty rt)).
        assert (H_tup2 : map.get G2 "_tup" = Some (TRecord rt)) by (unfold G2; get_var).
        apply TyELet with (t1 := grid_ty rt).
        1:{ apply key_remove_body_ty; try assumption; try discriminate; [ | apply map.get_put_same ].
            intros G H_G; eapply grid_key_ty; eassumption. }
        unfold G2 at 1; rewrite Properties.map.put_put_same; fold G2.
        apply TyELet with (t1 := TRecord rt).
        1:{ apply TyELet with (t1 := TRecord rt); [ constructor; exact H_tup2 | ].
            unfold G2. rewrite (Properties.map.put_put_diff _ "_acc" x) by congruence.
            rewrite (Properties.map.put_put_diff _ "_tup" x) by congruence.
            apply not_free_immut_put_ty2; [ exact H_fa | ]. apply not_free_immut_put_ty2; [ exact H_ft | ].
            exact H_new. }
        apply key_body_ty; try assumption; [ eapply grid_key_ty; [ apply map.get_put_same | eassumption | eassumption ] | apply map.get_put_same | ].
        rewrite map.get_put_diff by discriminate. unfold G2. apply map.get_put_same. }
    1:{ intros store env H_str H_env.
        pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
        destruct (interp_expr store env l) as [ | | | | vs | | | | | ] eqn:E_l; inversion H_v; subst.
        destruct (interp_cond_in _ _ store env x p (TRecord rt) vs H_Gs H_Ge ltac:(assumption) H_str H_env H_p
                    ltac:(assumption)) as (g & H_g).
        rewrite interp_grid_fold, (interp_map_if_in _ _ _ _ _ _ _ g vs E_l H_g).
        destruct (interp_rows_where served _ _ _ _ _ t0 t0 _ _ E_l H_g) as (rs & E_rs & H_rs).
        rewrite interp_EFold, E_rs, interp_grid_fold, E_l.
        rewrite <- (fold_dict_update_filter (grid_cell ax ay cs) g (fun v => interp_expr store (map.put env x v) new) _ _ H_rs).
        apply fold_right_ext; intros v a. apply interp_key_update_body; try assumption.
        intros env' w H. apply interp_grid_key, H. }
  Qed.
  Lemma int_value : forall v, type_of_value v TInt -> exists z, v = VInt z.
  Proof. intros * H. inversion H; eauto. Qed.

  Lemma grid_cell_int : forall ax ay cs v X Y,
      row_key ax v = VInt X -> row_key ay v = VInt Y -> grid_cell ax ay cs v = cell (X / cs) (Y / cs).
  Proof. intros * E_X E_Y. unfold grid_cell, cell. rewrite E_X, E_Y. reflexivity. Qed.

  Lemma interp_near_cond : forall x ax ay px py r (store env : locals) v X Y PX PY,
      map.get env x = Some v -> row_key ax v = VInt X -> row_key ay v = VInt Y ->
      interp_expr store env px = VInt PX -> interp_expr store env py = VInt PY ->
      interp_expr store env (near_cond x ax ay px py r)
      = VBool (negb (Z.ltb (r * r) ((X - PX) * (X - PX) + (Y - PY) * (Y - PY)))).
  Proof.
    intros * H_x E_X E_Y E_px E_py. unfold near_cond, sq. cbn [interp_expr]. unfold get_local. rewrite H_x, E_px, E_py.
    change (match v with VRecord l => record_proj ax l | _ => VUnit end) with (row_key ax v).
    change (match v with VRecord l => record_proj ay l | _ => VUnit end) with (row_key ay v).
    rewrite E_X, E_Y. reflexivity.
  Qed.

  Lemma near_cond_free : forall y x ax ay px py r,
      y <> x -> free_immut_in y px = false -> free_immut_in y py = false ->
      free_immut_in y (near_cond x ax ay px py r) = false.
  Proof.
    intros * H H_px H_py. unfold near_cond, sq. cbn [free_immut_in]. rewrite H_px, H_py.
    apply String.eqb_neq in H. rewrite H. reflexivity.
  Qed.

  Lemma near_body_free : forall y x ax ay px py r t1 t2,
      y <> x -> free_immut_in y px = false -> free_immut_in y py = false ->
      free_immut_in y (EIf (near_cond x ax ay px py r) (EBinop OBagInsert (EAtom (AEmptyBag t1)) (EVar x)) (EAtom (AEmptyBag t2)))
      = false.
  Proof.
    intros * H H_px H_py. cbn [free_immut_in]. rewrite near_cond_free by assumption.
    apply String.eqb_neq in H. rewrite H. reflexivity.
  Qed.

  Lemma near_cond_ty_inv : forall (Gstore G : tenv) x ax ay px py r,
      type_of Gstore G (near_cond x ax ay px py r) TBool ->
      exists rt, map.get G x = Some (TRecord rt) /\ int_attr rt ax = true /\ int_attr rt ay = true /\
                   type_of Gstore G px TInt /\ type_of Gstore G py TInt.
  Proof.
    intros * H. unfold near_cond, sq in H. inv_tys.
    repeat match goal with
      | H1 : map.get G x = Some _, H2 : map.get G x = Some _ |- _ => rewrite H1 in H2; injection H2 as H2; subst
      end.
    lazymatch goal with H : map.get G x = Some (TRecord ?rt) |- _ => exists rt end. unfold int_attr.
    lazymatch goal with H : access_record _ ax = _ |- _ => rewrite H end.
    lazymatch goal with H : access_record _ ay = _ |- _ => rewrite H end.
    auto.
  Qed.

  Lemma interp_near_cells : forall (store env : locals) GX GY,
      map.get env "_gx" = Some (VInt GX) -> map.get env "_gy" = Some (VInt GY) ->
      interp_expr store env near_cells = VBag (list_to_bag [cell (GX + 1) (GY + 1); cell GX (GY + 1); cell (GX + 1) GY; cell GX GY]).
  Proof.
    intros * H_x H_y. unfold near_cells, cell_at, plus1. cbn [interp_expr List.map]. rewrite !record_sort_cell.
    unfold get_local. rewrite H_x, H_y. reflexivity.
  Qed.

  Lemma interp_EFlatmap_Bag : forall (store env : locals) e1 x e2,
      interp_expr store env (EFlatmap LikeBag e1 x e2) =
        match interp_expr store env e1 with
        | VBag l1 => VBag (list_to_bag (flat_map (fun v => match interp_expr store (map.put env x v) e2 with
                                                           | VBag l2 => bag_to_list l2
                                                           | _ => nil
                                                           end) (bag_to_list l1)))
        | _ => VUnit
        end.
  Proof. reflexivity. Qed.

  Lemma cells_NoDup : forall GX GY, NoDup [cell (GX + 1) (GY + 1); cell GX (GY + 1); cell (GX + 1) GY; cell GX GY].
  Proof.
    intros. repeat constructor; cbn [In]; intros H; repeat destruct H as [ H | H ]; try contradiction;
      unfold cell in H; injection H; lia.
  Qed.

  Theorem near_head_sound : forall cs_of, expr_rule_sound (locals := locals) (near_head cs_of).
  Proof.
    unfold expr_rule_sound, near_head; intros cs_of Gstore Genv e t H_Gs H_Ge H_e.
    destruct (near_of e) as [ [ [ [ [ [ [ [ [ l x ] ax ] ay ] px ] py ] r ] t1 ] t2 ] | ] eqn:E;
      [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (cs_of ax ay l) as [ cs | ]; [ | split; [ exact H_e | intros; reflexivity ] ].
    destruct (near_ok cs r && near_fresh x l px py) eqn:E_ok; [ | split; [ exact H_e | intros; reflexivity ] ].
    apply near_of_spec in E as (-> & H_fx & H_fy).
    unfold near_ok, near_fresh in E_ok. cbn [forallb] in E_ok.
    repeat lazymatch goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [ ? ? ] end.
    repeat lazymatch goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    repeat lazymatch goal with H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H end.
    repeat lazymatch goal with
      | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
      | H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
      end.
    inversion H_e; subst.
    lazymatch goal with H : type_of _ _ (EUnop OBagOfList _) _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of_unop OBagOfList _ _ |- _ => inversion H; subst; clear H end.
    lazymatch goal with H : type_of _ _ l _ |- _ => rename H into H_l end.
    lazymatch goal with H : type_of _ _ (EIf _ _ _) _ |- _ => rename H into H_body end.
    pose proof H_body as H_b. inversion H_b; subst.
    lazymatch goal with H : type_of _ _ (near_cond _ _ _ _ _ _) _ |- _ => rename H into H_p end.
    pose proof H_p as H_p'. apply near_cond_ty_inv in H_p' as (rt & H_xr & H_ax & H_ay & H_px & H_py).
    rewrite map.get_put_same in H_xr. injection H_xr as ->.
    apply not_free_immut_put_ty in H_px; [ | exact H_fx ]. apply not_free_immut_put_ty in H_py; [ | exact H_fy ].
    pose proof (type_of__type_wf _ _ _ _ H_Gs H_Ge H_l) as H_wf. inversion H_wf; subst.
    lazymatch goal with H : type_wf (TRecord rt) |- _ => rename H into H_rwf end.
    assert (H_cwf : type_wf (TRecord cell_tl)) by (constructor; repeat constructor; cbn; intuition discriminate).
    set (G2 := map.put (map.put Genv "_gx" TInt) "_gy" TInt).
    assert (H_l2 : forall t', type_of Gstore (map.put G2 "_c" t') l (TList (TRecord rt))).
    1:{ intros t'. unfold G2. apply not_free_immut_put_ty2; [ assumption | ].
        apply not_free_immut_put_ty2; [ assumption | ]. apply not_free_immut_put_ty2; [ assumption | exact H_l ]. }
    split.
    1:{ unfold near_probe. apply TyELet with (t1 := TInt).
        1:{ apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | repeat constructor ].
            apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | exact H_px | repeat constructor ]. }
        apply TyELet with (t1 := TInt).
        1:{ apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | repeat constructor ].
            apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | | repeat constructor ].
            apply not_free_immut_put_ty2; assumption. }
        fold G2. apply TyEFlatmap_Bag with (t1 := TRecord rt).
        1:{ apply TyEFlatmap_Bag with (t1 := TRecord cell_tl).
            1:{ assert (H_gx : type_of Gstore G2 (EVar "_gx") TInt) by (constructor; unfold G2; get_var).
                assert (H_gy : type_of Gstore G2 (EVar "_gy") TInt) by (constructor; unfold G2; get_var).
                assert (H_plus : forall e, type_of Gstore G2 e TInt -> type_of Gstore G2 (plus1 e) TInt)
                  by (intros; apply TyEBinop with (t1 := TInt) (t2 := TInt); [ constructor | assumption | repeat constructor ]).
                unfold near_cells.
                repeat (apply TyEBinop with (t1 := TBag (TRecord cell_tl)) (t2 := TRecord cell_tl);
                        [ constructor | | apply cell_at_ty; auto ]).
                constructor. constructor. exact H_cwf. }
            unfold cell_bucket. apply TyEOptMatch with (t1 := TBag (TRecord rt)).
            1:{ apply TyEBinop with (t1 := grid_ty rt) (t2 := TRecord cell_tl).
                1: unfold grid_ty, dict_ty; constructor.
                1: apply grid_fold_ty; auto.
                1: constructor; apply map.get_put_same. }
            1: constructor; constructor; exact H_rwf.
            1: constructor; apply map.get_put_same. }
        unfold G2. rewrite (Properties.map.put_put_diff _ "_gy" x) by congruence.
        rewrite (Properties.map.put_put_diff _ "_gx" x) by congruence.
        apply not_free_immut_put_ty2; [ apply near_body_free; assumption | ].
        apply not_free_immut_put_ty2; [ apply near_body_free; assumption | exact H_body ]. }
    intros store env H_str H_env.
    pose proof (type_sound _ _ _ _ H_l H_Gs H_Ge _ _ H_str H_env) as H_v.
    destruct (interp_expr store env l) as [ | | | | rows | | | | | ] eqn:E_l; inversion H_v; subst.
    lazymatch goal with H : Forall _ rows |- _ => rename H into H_rows end.
    destruct (interp_cond_in _ _ store env x _ (TRecord rt) rows H_Gs H_Ge H_rwf H_str H_env H_p H_rows) as (g & H_g).
    rewrite (interp_filter_bag_in _ _ _ _ _ _ _ g rows E_l H_g).
    destruct (int_value _ (type_sound _ _ _ _ H_px H_Gs H_Ge _ _ H_str H_env)) as (PX & E_px).
    destruct (int_value _ (type_sound _ _ _ _ H_py H_Gs H_Ge _ _ H_str H_env)) as (PY & E_py).
    unfold near_probe.
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    change (interp_expr store ?env' (ELet ?e1 ?y ?e2)) with (interp_expr store (map.put env' y (interp_expr store env' e1)) e2).
    replace (interp_expr store env (EBinop ODiv (EBinop OMinus px (EAtom (AInt r))) (EAtom (AInt cs))))
      with (VInt ((PX - r) / cs)) by (cbn [interp_expr]; rewrite E_px; reflexivity).
    replace (interp_expr store (map.put env "_gx" (VInt ((PX - r) / cs)))
               (EBinop ODiv (EBinop OMinus py (EAtom (AInt r))) (EAtom (AInt cs))))
      with (VInt ((PY - r) / cs))
      by (cbn [interp_expr]; rewrite <- (not_free_immut_put_sem py "_gx" store env _ ltac:(assumption)), E_py; reflexivity).
    set (GX := (PX - r) / cs). set (GY := (PY - r) / cs).
    set (env2 := map.put (map.put env "_gx" (VInt GX)) "_gy" (VInt GY)).
    rewrite interp_flatmap_filter_bag, interp_EFlatmap_Bag, (interp_near_cells _ _ GX GY) by (unfold env2; get_var).
    destruct (fold_dict_step_wf (grid_cell ax ay cs) rows) as (D & E_D & _).
    assert (E_b : forall c, interp_expr store (map.put env2 "_c" c) (cell_bucket (grid_fold ax ay cs l))
                            = match dict_lookup c D with Some b => b | None => VBag nil end).
    1:{ intros c. unfold cell_bucket. cbn [interp_expr]. rewrite interp_grid_fold.
        unfold env2. rewrite <- (not_free_immut_put_sem l "_c" store _ _ ltac:(assumption)).
        rewrite <- (not_free_immut_put_sem l "_gy" store _ _ ltac:(assumption)).
        rewrite <- (not_free_immut_put_sem l "_gx" store _ _ ltac:(assumption)).
        rewrite E_l. cbn [dict_of]. rewrite E_D. unfold get_local. rewrite map.get_put_same. cbn [interp_binop].
        destruct (dict_lookup c D); [ | reflexivity ]. unfold get_local. rewrite map.get_put_same. reflexivity. }
    rewrite (flat_map_ext _ (fun c => match match dict_lookup c D with Some b => b | None => VBag nil end with
                                      | VBag l2 => bag_to_list l2
                                      | _ => nil
                                      end)) by (intros c; rewrite E_b; reflexivity).
    assert (E_G : forall v, interp_expr store (map.put env2 x v) (near_cond x ax ay px py r)
                            = interp_expr store (map.put env x v) (near_cond x ax ay px py r)).
    1:{ assert (F_gx : free_immut_in "_gx" (near_cond x ax ay px py r) = false) by (apply near_cond_free; assumption).
        assert (F_gy : free_immut_in "_gy" (near_cond x ax ay px py r) = false) by (apply near_cond_free; assumption).
        intros v. unfold env2. rewrite (Properties.map.put_put_diff _ "_gy" x) by congruence.
        rewrite (Properties.map.put_put_diff _ "_gx" x) by congruence.
        rewrite <- (not_free_immut_put_sem _ "_gy" store _ _ F_gy).
        rewrite <- (not_free_immut_put_sem _ "_gx" store _ _ F_gx).
        reflexivity. }
    set (C := [cell (GX + 1) (GY + 1); cell GX (GY + 1); cell (GX + 1) GY; cell GX GY]).
    set (FB := flat_map (fun c => filter (fun v => value_eqb (grid_cell ax ay cs v) c) rows) C).
    assert (H_FB : Permutation
                     (bag_to_list (list_to_bag (flat_map (fun c => match match dict_lookup c D with Some b => b | None => VBag nil end with
                                                                   | VBag l2 => bag_to_list l2
                                                                   | _ => nil
                                                                   end) (bag_to_list (list_to_bag C))))) FB).
    1:{ eapply perm_trans; [ apply list_to_bag_to_list_Permutation | ].
        eapply perm_trans; [ apply Permutation_flat_map, list_to_bag_to_list_Permutation | ].
        apply flat_map_Permutation_pointwise. intros c.
        rewrite (fold_dict_step_lookup _ _ _ _ E_D).
        destruct (filter _ rows) as [ | w ws ]; cbn [opt_bag]; [ constructor | apply list_to_bag_to_list_Permutation ]. }
    assert (H_in_rows : forall v, In v FB -> In v rows).
    1:{ intros v H_in. unfold FB in H_in. apply in_flat_map in H_in as (c & _ & H_in). apply filter_In in H_in. tauto. }
    f_equal. apply Permutation_list_to_bag_eq.
    eapply perm_trans; [ apply Permutation_filter with (g := g); [ | exact H_FB ] | ].
    1:{ intros v H_in. apply (Permutation_in _ H_FB), H_in_rows in H_in.
        rewrite E_G, (H_g v H_in). reflexivity. }
    eapply perm_trans; [ apply Permutation_filter with (g := g); [ intros; reflexivity | apply flat_map_buckets, cells_NoDup ] | ].
    rewrite filter_filter_impl; [ reflexivity | ].
    intros v H_in E_gv.
    assert (H_axi : access_record rt ax = Success TInt)
      by (unfold int_attr in H_ax; destruct (access_record rt ax) as [ [ ] | ]; try discriminate; reflexivity).
    assert (H_ayi : access_record rt ay = Success TInt)
      by (unfold int_attr in H_ay; destruct (access_record rt ay) as [ [ ] | ]; try discriminate; reflexivity).
    destruct (rows_int_key _ _ _ _ _ store env rows H_Gs H_Ge H_str H_env H_l H_axi E_l v H_in) as (_ & X & E_X).
    destruct (rows_int_key _ _ _ _ _ store env rows H_Gs H_Ge H_str H_env H_l H_ayi E_l v H_in) as (_ & Y & E_Y).
    pose proof (H_g v H_in) as E_c.
    rewrite (interp_near_cond _ _ _ _ _ r store _ v X Y PX PY) in E_c.
    2: apply map.get_put_same.
    2,3: assumption.
    2: rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_fx); exact E_px.
    2: rewrite <- (not_free_immut_put_sem _ _ _ _ _ H_fy); exact E_py.
    injection E_c as E_c. rewrite E_gv in E_c. apply Bool.negb_true_iff, Z.ltb_ge in E_c.
    pose proof (Z.square_nonneg (X - PX)). pose proof (Z.square_nonneg (Y - PY)).
    assert (H_dx : (X - PX) * (X - PX) <= r * r) by lia.
    assert (H_dy : (Y - PY) * (Y - PY) <= r * r) by lia.
    rewrite (grid_cell_int _ _ _ _ X Y E_X E_Y). apply existsb_exists.
    destruct (near_cell X PX r cs ltac:(assumption) ltac:(assumption) ltac:(assumption) H_dx) as [ E_cx | E_cx ];
      destruct (near_cell Y PY r cs ltac:(assumption) ltac:(assumption) ltac:(assumption) H_dy) as [ E_cy | E_cy ];
      exists (cell (X / cs) (Y / cs)); (split; [ | apply value_eqb_refl ]);
      unfold C; rewrite E_cx, E_cy; fold GX GY; cbn [In]; repeat first [ left; reflexivity | right ].
  Qed.
End WithMap.

Section Rules.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.
  Context {locals : map.map string value} {locals_ok : map.ok locals}.

  Definition grid_near_rule (ictx : list invariant) (_ : tenv) : expr -> expr := near_head (grid_cs ictx).

  Theorem grid_near_rule_sound : expr_rule_ictx_sound (locals := locals) grid_near_rule.
  Proof.
    apply (dep_expr_rule_ictx_sound (fun ictx => near_head (grid_cs ictx))). intros. apply near_head_sound.
  Qed.
End Rules.
