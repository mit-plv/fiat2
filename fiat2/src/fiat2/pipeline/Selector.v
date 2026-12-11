Require Import fiat2.Language fiat2.TypeSystem fiat2.FlatmapForms fiat2.KeyForms fiat2.constraint.Surface fiat2.pipeline.Pipeline
  fiat2.index.RangeIndex fiat2.index.UniqueIndex fiat2.index.CountIndex fiat2.index.GridIndex fiat2.index.TrigramIndex
  fiat2.rules.SplitAnd.
Require Import coqutil.Map.Interface coqutil.Datatypes.Result.
From Stdlib Require Import List String ZArith.
Import ListNotations.
Open Scope bool_scope.

(* What a read of a table asks of an index *)
Variant demand :=
  | DEq (ordered : bool) (ks : list string) | DRange (a : string) | DMin (a : string) | DCount (ks : list string)
  | DNear (ax ay : string) (r : Z) | DSimilar (a seps : string) | DContains (a : string) | DRangeEq (a b : string).

(* The rows of l satisfying p, as a list, a bag or a set *)
Definition filter_of (e : expr) : option (collection_tag * expr * string * expr) :=
  match e with
  | flatmap_filter_list l x p y _ _ | flatmap_filter_bag l x p y _ _ | flatmap_filter_set l x p y _ _ =>
      if String.eqb x y then Some (match e with EFlatmap tag _ _ _ => tag | _ => LikeList end, l, x, p) else None
  | _ => None
  end.

Definition table_of (l : expr) : option string :=
  match l with
  | ELoc t | EUnop OBagOfList (ELoc t) | EUnop OSetOfList (ELoc t) => Some t
  | _ => None
  end.

Definition pred_demand (ordered : bool) (x : string) (p : expr) : option demand :=
  match key_eq_of x p, range_of x p, sim_of x p, contains_of x p with
  | Some (ks, _), _, _, _ => Some (DEq ordered ks)
  | _, Some (a, _, _), _, _ => Some (DRange a)
  | _, _, Some (a, seps, _, _, _), _ => Some (DSimilar a seps)
  | _, _, _, Some (a, _) => Some (DContains a)
  | _, _, _, _ => None
  end.

(* A range on one attribute and an equality on another *)
Definition range_eq_demand (x : string) (p : expr) : option demand :=
  match p with
  | EBinop OAnd p1 p2 =>
      match range_of x p1, key_eq_of x p2 with
      | Some (a, _, _), Some ([b], _) => Some (DRangeEq a b)
      | _, _ => None
      end
  | _ => None
  end.

(* A filter's demand is its condition's, or else its first conjunct's, which SplitAnd separates *)
Definition filter_demand (tag : collection_tag) (x : string) (p : expr) : option demand :=
  let ordered := match tag with LikeList => true | _ => false end in
  match pred_demand ordered x p, range_eq_demand x p with
  | Some d, _ | None, Some d => Some d
  | None, None => match conj_of p with Some (p1, _) => pred_demand ordered x p1 | None => None end
  end.

(* The demand of the node e on a table, if any, and the subterms that may hold more *)
Definition node_demand (e : expr) : option (string * demand * list expr) :=
  match count_read_of e, min_of e, near_of e, filter_of e with
  | Some (ks, l, k), _, _, _ => option_map (fun t => (t, DCount ks, [k])) (table_of l)
  | _, Some (a, l), _, _ => option_map (fun t => (t, DMin a, [])) (table_of l)
  | _, _, Some (l, _, ax, ay, px, py, r, _, _), _ => option_map (fun t => (t, DNear ax ay r, [px; py])) (table_of l)
  | _, _, _, Some (tag, l, x, p) =>
      match table_of l, filter_demand tag x p with
      | Some t, Some d => Some (t, d, [p])
      | _, _ => None
      end
  | _, _, _, _ => None
  end.

Definition subexprs (e : expr) : list expr :=
  match e with
  | EVar _ | ELoc _ | EAtom _ => []
  | EUnop _ e | EAccess e _ | EACFold _ e | EACIFold _ e | ESort _ e => [e]
  | EBinop _ e1 e2 | ELet e1 _ e2 | EFlatmap _ e1 _ e2 => [e1; e2]
  | ETernop _ e1 e2 e3 | EIf e1 e2 e3 | EFold e1 e2 _ _ e3 | EOptMatch e1 e2 _ e3 => [e1; e2; e3]
  | ERecord l => List.map snd l
  end.

Fixpoint expr_demands (fuel : nat) (e : expr) : list (string * demand) :=
  match fuel with
  | O => []
  | S fuel =>
      match node_demand e with
      | Some (t, d, es) => (t, d) :: flat_map (expr_demands fuel) es
      | None => flat_map (expr_demands fuel) (subexprs e)
      end
  end.

Fixpoint expr_size (e : expr) : nat :=
  S match e with
    | EVar _ | ELoc _ | EAtom _ => 0
    | EUnop _ e | EAccess e _ | EACFold _ e | EACIFold _ e | ESort _ e => expr_size e
    | EBinop _ e1 e2 | ELet e1 _ e2 | EFlatmap _ e1 _ e2 => expr_size e1 + expr_size e2
    | ETernop _ e1 e2 e3 | EIf e1 e2 e3 | EFold e1 e2 _ _ e3 | EOptMatch e1 e2 _ e3 => expr_size e1 + expr_size e2 + expr_size e3
    | ERecord l => (fix sz l := match l with nil => 0 | (_, e) :: l => expr_size e + sz l end) l
    end.

Fixpoint command_demands (c : command) : list (string * demand) :=
  let ed e := expr_demands (expr_size e) e in
  match c with
  | CSkip => []
  | CSeq c1 c2 => command_demands c1 ++ command_demands c2
  | CLet e _ c | CLetMut e _ _ _ c | CForeach e _ c => ed e ++ command_demands c
  | CAssign _ e => ed e
  | CIf e c1 c2 => ed e ++ command_demands c1 ++ command_demands c2
  end.

(* Each table with its declared keys *)
Fixpoint tables_of (sc : scommand) : list (string * list (list string)) :=
  match sc with
  | SLetConstrained x _ ds c =>
      (x, List.map fst (flat_map (fun i => match key_of_inv i with Some k => [k] | None => [] end) (decl_invs x ds)))
        :: tables_of c
  | SSeq c1 c2 | SIf _ c1 c2 => tables_of c1 ++ tables_of c2
  | SLet _ _ c | SLetMut _ _ c | SForeach _ _ c => tables_of c
  | SAssign _ _ c => tables_of c
  | SSkip => []
  end.

Fixpoint names_eqb (l1 l2 : list string) : bool :=
  match l1, l2 with
  | nil, nil => true
  | a :: l1, b :: l2 => String.eqb a b && names_eqb l1 l2
  | _, _ => false
  end.

Definition dedup {A} (eqb : A -> A -> bool) (l : list A) : list A :=
  fold_left (fun acc a => if existsb (eqb a) acc then acc else acc ++ [a]) l [].

Definition single (ks : list string) : option string := match ks with [a] => Some a | _ => None end.

(* The indexes serving the demands ds on a table with the declared keys keys: unique on each key, a list
   index on an attribute some read needs in order, otherwise a bag index, and the index each other demand
   names; the trigram index is keyed by the first single-attribute key. A range with an equality on a
   non-key wants a nested index, which also serves the ranges on its outer attribute but not their least
   value; with an equality on a key it wants a ranged index, the key's unique index serving the equality.
   A least value wants a min index, and a ranged index to keep it up to date.
   The order of kinds only names them. *)
Definition choices_of (keys : list (list string)) (ds : list demand) : list index_choice :=
  let is_key ks := existsb (names_eqb ks) keys in
  let eq_attrs ordered :=
    dedup String.eqb (flat_map (fun d => match d with
                                         | DEq o ks => if Bool.eqb o ordered && negb (is_key ks) then
                                                         match single ks with Some a => [a] | None => [] end
                                                       else []
                                         | _ => [] end) ds) in
  let listed := eq_attrs true in
  let bagged := filter (fun a => negb (existsb (String.eqb a) listed)) (eq_attrs false) in
  let pk := match flat_map (fun ks => match single ks with Some a => [a] | None => [] end) keys with
            | a :: _ => Some a | nil => None end in
  let texts := dedup (fun p q => String.eqb (fst p) (fst q))
                 (flat_map (fun d => match d with DSimilar a seps => [(a, seps)] | DContains a => [(a, ""%string)]
                                                  | _ => [] end) ds) in
  let counts := dedup names_eqb (flat_map (fun d => match d with DCount ks => [ks] | _ => [] end) ds) in
  let nested := dedup (fun p q => String.eqb (fst p) (fst q) && String.eqb (snd p) (snd q))
                  (flat_map (fun d => match d with DRangeEq a b => if is_key [b] then [] else [(a, b)] | _ => [] end) ds) in
  let mins := dedup String.eqb (flat_map (fun d => match d with DMin a => [a] | _ => [] end) ds) in
  let ranges := filter (fun a => existsb (String.eqb a) mins || negb (existsb (fun p => String.eqb a (fst p)) nested))
                  (dedup String.eqb (flat_map (fun d => match d with
                                                         | DRange a | DMin a => [a]
                                                         | DRangeEq a b => if is_key [b] then [a] else []
                                                         | _ => [] end) ds)) in
  let near := fold_left (fun acc d => match d, acc with
                                      | DNear ax ay r, None => Some (ax, ay, r)
                                      | DNear _ _ r, Some (ax0, ay0, s) => Some (ax0, ay0, Z.max r s)
                                      | _, _ => acc end) ds None in
  List.map UniqIdx keys ++ List.map ListIdx listed
  ++ (match pk with Some k => List.map (fun '(a, seps) => TriIdx a k seps) texts | None => [] end)
  ++ List.map DictIdx bagged ++ List.map CountIdx counts ++ List.map RangeIdx ranges
  ++ (match near with Some (ax, ay, r) => [GridIdx ax ay (2 * r)] | None => [] end)
  ++ List.map (fun p => NestIdx (fst p) (snd p)) nested ++ List.map MinIdx mins.

Section WithMap.
  Context {tenv : map.map string type} {tenv_ok : map.ok tenv}.

  (* The program with its reads in the shapes the index rules match, before any index exists *)
  Definition normalize (Gstore Genv : tenv) (sc : scommand) : result command :=
    compile Gstore Genv
      (guard_pass :: List.map pass_of [KeyRecord; OrientEq; SwapFlatmapIf; IfIntoFlatmap; AnnotateCollection;
                                       PushDownCollection])
      [] sc.

  Definition demands_of (Gstore Genv : tenv) (sc : scommand) : result (list (string * demand)) :=
    match normalize Gstore Genv sc with
    | Success c => Success (command_demands c)
    | Failure e => Failure e
    end.

  (* The indexes of each table that some read demands *)
  Definition select (Gstore Genv : tenv) (sc : scommand) : result anno_program :=
    match demands_of Gstore Genv sc with
    | Success ds =>
        Success {| program := sc;
                   indexes := filter (fun ti => negb (match snd ti with nil => true | _ => false end))
                                (List.map (fun '(t, keys) =>
                                             (t, choices_of keys (List.map snd (filter (fun d => String.eqb (fst d) t) ds))))
                                   (tables_of sc)) |}
    | Failure e => Failure e
    end.
End WithMap.
