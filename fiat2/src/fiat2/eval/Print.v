From Stdlib Require Import String List ZArith DecimalString Ascii.
Require Import fiat2.Language fiat2.constraint.Surface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope bool_scope.

(* Prints programs in the concrete syntax of eval/README.md. An abbreviation (name, parameter, body) is printed
   in place of its body, and in place of a let binding its parameter around its body. *)

Definition abbrev : Type := string * option string * expr.

Definition nl : string := String (ascii_of_nat 10) EmptyString.

Definition sep (s : string) (l : list string) : string := String.concat s l.

Definition z_str (z : Z) : string := NilZero.string_of_int (Z.to_int z).

Definition paren (p : string * nat) (lvl : nat) : string :=
  if Nat.leb (snd p) lvl then fst p else "(" ++ fst p ++ ")".

Definition mem (x : string) (l : list string) : bool := existsb (String.eqb x) l.

Definition tag_eqb (t t' : collection_tag) : bool :=
  match t, t' with
  | LikeList, LikeList | LikeBag, LikeBag | LikeSet, LikeSet => true
  | _, _ => false
  end.

(* Inlining *)

Fixpoint path_vars (e : expr) : option (list string) :=
  match e with
  | EVar x => Some [x]
  | ELoc _ => Some []
  | EAccess e _ => path_vars e
  | _ => None
  end.

(* The free variables of an expression worth inlining: an access path, or a record of them *)
Definition inline_vars (e : expr) : option (list string) :=
  match e with
  | ERecord l =>
      fold_right (fun f acc => match path_vars (snd f), acc with
                               | Some v, Some vs => Some (v ++ vs)%list
                               | _, _ => None
                               end) (Some []) l
  | _ => path_vars e
  end.

Definition lift2 {A B C : Type} (f : A -> B -> C) (a : option A) (b : option B) : option C :=
  match a, b with Some a, Some b => Some (f a b) | _, _ => None end.

Definition lift3 {A B C D : Type} (f : A -> B -> C -> D) (a : option A) (b : option B) (c : option C) : option D :=
  match a, b, c with Some a, Some b, Some c => Some (f a b c) | _, _, _ => None end.

Fixpoint repath (z : string) (a e : expr) : expr :=
  match e with
  | EVar y => if String.eqb y z then a else e
  | EAccess p f => EAccess (repath z a p) f
  | _ => e
  end.

(* A field of a record literal, when it is an access path or an atom *)
Definition reduce_access (e : expr) : expr :=
  let small := fun e => match path_vars e, e with Some _, _ | _, EAtom _ => true | _, _ => false end in
  match e with
  | EAccess (ERecord l) f =>
      match find (fun g => String.eqb (fst g) f) l with
      | Some g => if small (snd g) then snd g else e
      | None => e
      end
  | EAccess (ELet a z (ERecord l)) f =>
      match find (fun g => String.eqb (fst g) f) l, path_vars a with
      | Some g, Some _ => if small (snd g) then repath z a (snd g) else e
      | _, _ => e
      end
  | _ => e
  end.

(* e with x replaced by a, whose free variables are fv; None where a binder would capture one *)
Fixpoint subst (x : string) (a : expr) (fv : list string) (e : expr) {struct e} : option expr :=
  match e with
  | EVar z => Some (if String.eqb z x then a else e)
  | ELoc _ | EAtom _ => Some e
  | EUnop o e1 => option_map (EUnop o) (subst x a fv e1)
  | EBinop o e1 e2 => lift2 (EBinop o) (subst x a fv e1) (subst x a fv e2)
  | ETernop o e1 e2 e3 => lift3 (ETernop o) (subst x a fv e1) (subst x a fv e2) (subst x a fv e3)
  | EIf e1 e2 e3 => lift3 EIf (subst x a fv e1) (subst x a fv e2) (subst x a fv e3)
  | ELet e1 z e2 =>
      if String.eqb z x then option_map (fun e1 => ELet e1 z e2) (subst x a fv e1)
      else if mem z fv then None
      else lift2 (fun e1 e2 => ELet e1 z e2) (subst x a fv e1) (subst x a fv e2)
  | EFlatmap t e1 z e2 =>
      if String.eqb z x then option_map (fun e1 => EFlatmap t e1 z e2) (subst x a fv e1)
      else if mem z fv then None
      else lift2 (fun e1 e2 => EFlatmap t e1 z e2) (subst x a fv e1) (subst x a fv e2)
  | EFold e1 e2 v acc e3 =>
      if String.eqb v x || String.eqb acc x then
        lift2 (fun e1 e2 => EFold e1 e2 v acc e3) (subst x a fv e1) (subst x a fv e2)
      else if mem v fv || mem acc fv then None
      else lift3 (fun e1 e2 e3 => EFold e1 e2 v acc e3) (subst x a fv e1) (subst x a fv e2) (subst x a fv e3)
  | EACFold ag e1 => option_map (EACFold ag) (subst x a fv e1)
  | EACIFold ag e1 => option_map (EACIFold ag) (subst x a fv e1)
  | ERecord l =>
      option_map ERecord
        ((fix go (l : list (string * expr)) : option (list (string * expr)) :=
            match l with
            | nil => Some nil
            | (f, e1) :: l => lift2 (fun e1 l => (f, e1) :: l) (subst x a fv e1) (go l)
            end) l)
  | EAccess r f => option_map (fun r => reduce_access (EAccess r f)) (subst x a fv r)
  | EOptMatch e1 e2 z e3 =>
      if String.eqb z x then lift2 (fun e1 e2 => EOptMatch e1 e2 z e3) (subst x a fv e1) (subst x a fv e2)
      else if mem z fv then None
      else lift3 (fun e1 e2 e3 => EOptMatch e1 e2 z e3) (subst x a fv e1) (subst x a fv e2) (subst x a fv e3)
  | ESort t e1 => option_map (ESort t) (subst x a fv e1)
  end.

(* Recognized forms *)

Definition is_empty (t : collection_tag) (e : expr) : bool :=
  match t, e with
  | LikeList, EAtom (ANil _) | LikeBag, EAtom (AEmptyBag _) | LikeSet, EAtom (AEmptySet _) => true
  | _, _ => false
  end.

Definition singleton (t : collection_tag) (e : expr) : option expr :=
  match t, e with
  | LikeList, EBinop OCons r (EAtom (ANil _)) => Some r
  | LikeBag, EBinop OBagInsert (EAtom (AEmptyBag _)) r => Some r
  | LikeSet, EBinop OSetInsert (EAtom (AEmptySet _)) r => Some r
  | _, _ => None
  end.

Fixpoint elems (t : collection_tag) (e : expr) : option (list expr) :=
  match t, e with
  | LikeBag, EBinop OBagInsert b v | LikeSet, EBinop OSetInsert b v => option_map (fun l => l ++ [v])%list (elems t b)
  | _, _ => if is_empty t e then Some [] else None
  end.

Inductive step_kind := SBag | SSet | SNum | SList.

(* d[k += v], and d[k ::= v] *)
Definition add_step (e : expr) : option (expr * expr * expr * step_kind) :=
  match e with
  | ETernop OInsert d k (EBinop OCons v (EOptMatch (EBinop OLookup d' k') (EAtom (ANil _)) b (EVar b'))) =>
      if expr_eqb d d' && expr_eqb k k' && String.eqb b b' then Some (d, k, v, SList) else None
  | ETernop OInsert d k (EBinop o (EOptMatch (EBinop OLookup d' k') z b (EVar b')) v) =>
      if expr_eqb d d' && expr_eqb k k' && String.eqb b b' then
        match o, z with
        | OBagInsert, EAtom (AEmptyBag _) => Some (d, k, v, SBag)
        | OSetInsert, EAtom (AEmptySet _) => Some (d, k, v, SSet)
        | OPlus, EAtom (AInt Z0) => Some (d, k, v, SNum)
        | _, _ => None
        end
      else None
  | _ => None
  end.

(* d[k: {|v|} ~> {|v'|}] *)
Definition swap_step (e : expr) : option (expr * expr * expr * expr) :=
  match e with
  | ETernop OInsert d k
      (EBinop OBagInsert
         (EOptMatch (EBinop OLookup d' k') z b (EBinop OBagDiff (EVar b') (EBinop OBagInsert z' v))) v') =>
      if expr_eqb d d' && expr_eqb k k' && String.eqb b b' && is_empty LikeBag z && is_empty LikeBag z'
      then Some (d, k, v, v') else None
  | _ => None
  end.

(* d[k -= v] *)
Definition remove_step (e : expr) : option (expr * expr * expr * step_kind) :=
  match e with
  | EOptMatch (EBinop OLookup d k) d1 b
      (ELet (EBinop o (EVar b1) (EBinop o' z v)) b2
         (EIf (EBinop OEq (EVar b3) z') (EBinop ODelete d2 k2) (ETernop OInsert d3 k3 (EVar b4)))) =>
      if expr_eqb d d1 && expr_eqb d d2 && expr_eqb d d3 && expr_eqb k k2 && expr_eqb k k3
         && String.eqb b b1 && String.eqb b b2 && String.eqb b b3 && String.eqb b b4 then
        match o, o' with
        | OBagDiff, OBagInsert =>
            if is_empty LikeBag z && is_empty LikeBag z' then Some (d, k, v, SBag) else None
        | OSetDiff, OSetInsert =>
            if is_empty LikeSet z && is_empty LikeSet z' then Some (d, k, v, SSet) else None
        | _, _ => None
        end
      else None
  | EOptMatch (EBinop OLookup d k) d1 m
      (EIf (EBinop OEq (EVar m1) c) (EBinop ODelete d2 k2) (ETernop OInsert d3 k3 (EBinop OMinus (EVar m2) c'))) =>
      if expr_eqb d d1 && expr_eqb d d2 && expr_eqb d d3 && expr_eqb k k2 && expr_eqb k k3
         && String.eqb m m1 && String.eqb m m2 && expr_eqb c c'
      then Some (d, k, c, SNum) else None
  | EOptMatch (EBinop OLookup d k) d1 b
      (ELet (EFlatmap LikeList (EVar b1) y
               (EIf (EUnop ONot (EBinop OEq (EVar y1) v)) (EBinop OCons (EVar y2) (EAtom (ANil _))) (EAtom (ANil _)))) b2
         (EIf (EBinop OEq (EAtom (ANil _)) (EVar b3)) (EBinop ODelete d2 k2) (ETernop OInsert d3 k3 (EVar b4)))) =>
      if expr_eqb d d1 && expr_eqb d d2 && expr_eqb d d3 && expr_eqb k k2 && expr_eqb k k3
         && String.eqb b b1 && String.eqb b b2 && String.eqb b b3 && String.eqb b b4 && String.eqb y y1 && String.eqb y y2
      then Some (d, k, v, SList) else None
  | _ => None
  end.

Definition key_attrs (tup : string) (k : expr) : option (list string) :=
  match k with
  | EAccess (EVar t) a => if String.eqb t tup then Some [a] else None
  | ERecord l =>
      fold_right (fun f acc => match snd f, acc with
                               | EAccess (EVar t) a, Some l =>
                                   if String.eqb t tup && String.eqb a (fst f) then Some (a :: l) else None
                               | _, _ => None
                               end) (Some []) l
  | _ => None
  end.

Definition is_pad (e : expr) : option expr :=
  match e with
  | EBinop OConcatString (EAtom (AString s1)) (EBinop OConcatString w (EAtom (AString s2))) =>
      if String.eqb s1 "  " && String.eqb s2 " " then Some w else None
  | _ => None
  end.

(* The index whose step on the row tup into the accumulator acc is body *)
Definition index_of (dk : dict_kind) (tup acc : string) (body : expr) : option string :=
  match body with
  | ETernop OInsert (EVar a) k (EVar t) =>
      if String.eqb a acc && String.eqb t tup then
        option_map (fun l => "unique_index(" ++ sep ", " l ++ ")") (key_attrs tup k)
      else None
  | EFold (EBinop OWords (EAtom (AString seps)) (EAccess (EVar t) x)) (EVar a) w wacc
      (EFold (EUnop OTrigrams pw) (EVar wacc') g gacc step) =>
      match is_pad pw, add_step step with
      | Some (EVar w'), Some (EVar gacc', EVar g', EAccess (EVar t') pk, SSet) =>
          if String.eqb t tup && String.eqb t' tup && String.eqb a acc && String.eqb w w' && String.eqb wacc wacc'
             && String.eqb g g' && String.eqb gacc gacc'
          then Some ("tri_index(" ++ x ++ ", " ++ pk ++ ", '" ++ seps ++ "')") else None
      | _, _ => None
      end
  | ETernop OInsert (EVar a) (EAccess (EVar t) x) (ELet (EOptMatch (EBinop OLookup (EVar a1) (EAccess (EVar t1) x1)) _ _ _) inn inner) =>
      match add_step inner with
      | Some (EVar inn1, EAccess (EVar t2) y, EVar t3, SBag) =>
          if String.eqb a acc && String.eqb a1 acc && String.eqb inn inn1 && String.eqb x x1
             && forallb (String.eqb tup) [t; t1; t2; t3]
          then Some ("nested_index(" ++ x ++ ", " ++ y ++ ")") else None
      | _ => None
      end
  | _ =>
      match add_step body with
      | Some (EVar a, k, EVar t, SBag) =>
          if String.eqb a acc && String.eqb t tup then
            match key_attrs tup k, k with
            | Some [x], _ => Some (match dk with Ranged => "range_index(" | Unranged => "bag_index(" end ++ x ++ ")")
            | _, ERecord [(fx, EBinop ODiv (EAccess (EVar t1) x) (EAtom (AInt cs)));
                          (fy, EBinop ODiv (EAccess (EVar t2) y) (EAtom (AInt cs')))] =>
                if String.eqb fx "cx" && String.eqb fy "cy" && String.eqb t1 tup && String.eqb t2 tup && Z.eqb cs cs'
                then Some ("grid_index(" ++ x ++ ", " ++ y ++ ", " ++ z_str cs ++ ")") else None
            | _, _ => None
            end
          else None
      | Some (EVar a, k, EVar t, SList) =>
          if String.eqb a acc && String.eqb t tup then
            option_map (fun l => "list_index(" ++ sep ", " l ++ ")") (key_attrs tup k)
          else None
      | Some (EVar a, k, EAtom (AInt (Zpos xH)), SNum) =>
          if String.eqb a acc then
            option_map (fun l => "count_index(" ++ sep ", " l ++ ")") (key_attrs tup k)
          else None
      | _ => None
      end
  end.

(* The variable all of whose fields a record copies *)
Definition copied_from (l : list (string * expr)) : option string :=
  match l with
  | (f, EAccess (EVar q) f') :: l' =>
      if String.eqb f f'
         && forallb (fun p => match snd p with
                              | EAccess (EVar q') f' => String.eqb q q' && String.eqb (fst p) f'
                              | _ => false
                              end) l'
      then Some q else None
  | _ => None
  end.

Definition find_abbrev (ab : list abbrev) (e : expr) : option string :=
  option_map (fun a => match a with
                       | (name, Some w, _) => name ++ "(" ++ w ++ ")"
                       | (name, None, _) => name
                       end)
    (find (fun a => match a with (_, _, body) => expr_eqb body e end) ab).

Definition find_param (ab : list abbrev) (x : string) (e : expr) : option string :=
  option_map (fun a => match a with (name, _, _) => name end)
    (find (fun a => match a with
                    | (_, Some w, body) => String.eqb w x && expr_eqb body e
                    | _ => false
                    end) ab).

Definition rm (x : string) (l : list string) : list string := filter (fun y => negb (String.eqb y x)) l.

Fixpoint fv (e : expr) : list string :=
  match e with
  | EVar x => [x]
  | ELoc _ | EAtom _ => []
  | EUnop _ e1 | EACFold _ e1 | EACIFold _ e1 | EAccess e1 _ | ESort _ e1 => fv e1
  | EBinop _ e1 e2 => fv e1 ++ fv e2
  | ETernop _ e1 e2 e3 | EIf e1 e2 e3 => fv e1 ++ fv e2 ++ fv e3
  | ELet e1 x e2 | EFlatmap _ e1 x e2 => fv e1 ++ rm x (fv e2)
  | EFold e1 e2 v acc e3 => fv e1 ++ fv e2 ++ rm v (rm acc (fv e3))
  | ERecord l => (fix go (l : list (string * expr)) := match l with nil => nil | (_, e1) :: l => fv e1 ++ go l end) l
  | EOptMatch e1 e2 x e3 => fv e1 ++ fv e2 ++ rm x (fv e3)
  end%list.

Definition is_named (ab : list abbrev) (e : expr) : bool :=
  match find_abbrev ab e, e with
  | Some _, _ => true
  | None, ELet a z b => match find_param ab z b, path_vars a with Some _, Some _ => true | _, _ => false end
  | None, _ => false
  end.

Definition is_step (e : expr) : bool :=
  match e, add_step e, remove_step e, swap_step e with
  | EBinop ODelete _ _, _, _, _ => true
  | _, None, None, None => false
  | _, _, _, _ => true
  end.

(* Inlines, bottom up, the lets of access paths, records of them, abbreviated expressions and dictionary writes *)
Fixpoint simp (ab : list abbrev) (e : expr) {struct e} : expr :=
  if is_named ab e then e else
  match e with
  | EVar _ | ELoc _ | EAtom _ => e
  | EUnop o e1 => EUnop o (simp ab e1)
  | EBinop o e1 e2 => EBinop o (simp ab e1) (simp ab e2)
  | ETernop o e1 e2 e3 => ETernop o (simp ab e1) (simp ab e2) (simp ab e3)
  | EIf e1 e2 e3 => EIf (simp ab e1) (simp ab e2) (simp ab e3)
  | ELet e1 x e2 =>
      let e1 := simp ab e1 in
      let e2 := simp ab e2 in
      let vs := match inline_vars e1 with
                | Some vs => Some vs
                | None => if is_named ab e1 || is_step e1 then Some (fv e1) else None
                end in
      match vs with
      | Some vs => match subst x e1 vs e2 with Some e' => e' | None => ELet e1 x e2 end
      | None => ELet e1 x e2
      end
  | EFlatmap t e1 x e2 => EFlatmap t (simp ab e1) x (simp ab e2)
  | EFold e1 e2 v acc e3 => EFold (simp ab e1) (simp ab e2) v acc (simp ab e3)
  | EACFold ag e1 => EACFold ag (simp ab e1)
  | EACIFold ag e1 => EACIFold ag (simp ab e1)
  | ERecord l =>
      ERecord ((fix go (l : list (string * expr)) := match l with nil => nil | (f, e1) :: l => (f, simp ab e1) :: go l end) l)
  | EAccess r f => reduce_access (EAccess (simp ab r) f)
  | EOptMatch e1 e2 x e3 => EOptMatch (simp ab e1) (simp ab e2) x (simp ab e3)
  | ESort t e1 => ESort t (simp ab e1)
  end.

Definition bound (e : expr) : option (option expr) :=
  match e with
  | EAtom (ANone _) => Some None
  | EUnop OSome e => Some (Some e)
  | _ => None
  end.

Inductive assoc := ALeft | ARight | ANone'.

Definition binop_info (o : binop) : option (string * nat * assoc) :=
  match o with
  | OTimes => Some ("*", 2, ALeft) | ODiv => Some ("/", 2, ALeft) | OMod => Some ("%", 2, ALeft)
  | OPlus => Some ("+", 3, ALeft) | OMinus => Some ("-", 3, ALeft)
  | OBagDiff => Some ("-", 3, ALeft) | OSetDiff => Some ("-", 3, ALeft) | ODelete => Some ("-", 3, ALeft)
  | OSetUnion => Some ("∪", 3, ALeft) | OSetIntersect => Some ("∩", 3, ALeft)
  | OConcat => Some ("++", 3, ARight) | OConcatString => Some ("++", 3, ARight) | OCons => Some ("::", 3, ARight)
  | OLess => Some ("<", 4, ANone') | OEq => Some ("==", 4, ANone')
  | OAnd => Some ("&&", 5, ARight) | OOr => Some ("||", 6, ARight)
  | _ => None
  end.

Definition binop_fun (o : binop) : string :=
  match o with
  | ORange => "range" | OSetMem => "mem" | OStrContains => "contains" | OWords => "words"
  | OBagInsert => "bag_insert" | OSetInsert => "set_insert" | OLookup => "lookup"
  | _ => "op"
  end.

Definition unop_fun (o : unop) : string :=
  match o with
  | OLength => "len" | OLengthString => "strlen" | OStringOfInt => "string" | OSome => "some"
  | ODictValues => "values" | OSetOfBag | OSetOfList => "set" | OBagOfList => "bag" | OSetSize => "size"
  | ODictMinKey => "minkey" | OTrigrams => "trigrams" | ONeg => "neg" | ONot => "not"
  end.

Definition print_atom (a : atom) : string * nat :=
  match a with
  | AInt z => (z_str z, if Z.ltb z 0 then 1 else 0)
  | ABool b => (if b then "true" else "false", 0)
  | AString s => ("'" ++ s ++ "'", 0)
  | ANil _ => ("[]", 0)
  | ANone _ => ("none", 0)
  | AEmptyDict _ _ => ("{:}", 0)
  | AEmptyBag _ => ("{||}", 0)
  | AEmptySet _ => ("∅", 0)
  | AUnit => ("()", 0)
  end.

Definition comp_open (t : collection_tag) : string :=
  match t with LikeList => "[" | LikeBag => "{| " | LikeSet => "{ " end.

Definition comp_close (t : collection_tag) : string :=
  match t with LikeList => "]" | LikeBag => " |}" | LikeSet => " }" end.

Definition step_val (k : step_kind) (v : string) : string :=
  match k with SBag => "{|" ++ v ++ "|}" | SSet => "{" ++ v ++ "}" | SNum => v | SList => "[" ++ v ++ "]" end.

(* Expressions, printed with their precedence level: 0 for atomic, up to 9 for if, let and match *)
Fixpoint pe (n : nat) (ab : list abbrev) (e : expr) {struct n} : string * nat :=
  match n with
  | O => ("...", 0)
  | S n =>
  let p := fun e => fst (pe n ab e) in
  let pa := fun e lvl => paren (pe n ab e) lvl in
  match find_abbrev ab e with
  | Some s => (s, 0)
  | None =>
  match e with
  | EVar x | ELoc x => (x, 0)
  | EAtom a => print_atom a
  | EUnop ONot (EBinop OEq a b) => (pa a 3 ++ " != " ++ pa b 3, 4)
  | EUnop ONot a => ("!" ++ pa a 0, 1)
  | EUnop ONeg a => ("-" ++ pa a 0, 1)
  | EUnop o a => (unop_fun o ++ "(" ++ p a ++ ")", 0)
  | EBinop o a b =>
      match o with
      | OTimes => if expr_eqb a b then (pa a 0 ++ "^2", 1) else (pa a 2 ++ " * " ++ pa b 1, 2)
      | OLookup => (pa a 0 ++ "[" ++ p b ++ "]", 0)
      | OBagInsert | OSetInsert =>
          let t := match o with OBagInsert => LikeBag | _ => LikeSet end in
          match elems t e with
          | Some l => (match t with LikeBag => "{|" | _ => "{" end ++ sep ", " (List.map p l)
                       ++ match t with LikeBag => "|}" | _ => "}" end, 0)
          | None => match t with
                    | LikeBag => (pa a 3 ++ " + {|" ++ p b ++ "|}", 3)
                    | _ => (pa a 3 ++ " ∪ {" ++ p b ++ "}", 3)
                    end
          end
      | OCons => match b with
                 | EAtom (ANil _) => ("[" ++ p a ++ "]", 0)
                 | _ => (pa a 2 ++ " :: " ++ pa b 3, 3)
                 end
      | _ =>
          match is_pad e, binop_info o with
          | Some w, _ => ("pad(" ++ p w ++ ")", 0)
          | None, Some (s, lvl, asc) =>
              let l := match asc with ALeft => lvl | _ => lvl - 1 end in
              let r := match asc with ARight => lvl | _ => lvl - 1 end in
              (pa a l ++ " " ++ s ++ " " ++ pa b r, lvl)
          | None, None => (binop_fun o ++ "(" ++ p a ++ ", " ++ p b ++ ")", 0)
          end
      end
  | ETernop OInsert d k v =>
      match swap_step e, add_step e with
      | Some (d, k, v, v'), _ => (pa d 0 ++ "[" ++ p k ++ ": {|" ++ p v ++ "|} ~> {|" ++ p v' ++ "|}]", 0)
      | None, Some (d, k, v, SList) => (pa d 0 ++ "[" ++ p k ++ " ::= " ++ p v ++ "]", 0)
      | None, Some (d, k, v, kd) => (pa d 0 ++ "[" ++ p k ++ " += " ++ step_val kd (p v) ++ "]", 0)
      | None, None => (pa d 0 ++ "[" ++ p k ++ " := " ++ p v ++ "]", 0)
      end
  | ETernop ODictRange d lo hi | ETernop ODictRangeDelete d lo hi =>
      let pre := match e with ETernop ODictRangeDelete _ _ _ => pa d 3 ++ " - [" | _ => pa d 0 ++ "[" end in
      match bound lo, bound hi with
      | Some l, Some h =>
          (pre ++ match l with Some l => p l ++ " " | None => "" end ++ ".."
               ++ match h with Some h => " " ++ p h | None => "" end ++ ")",
           match e with ETernop ODictRangeDelete _ _ _ => 3 | _ => 0 end)
      | _, _ => ("range(" ++ p d ++ ", " ++ p lo ++ ", " ++ p hi ++ ")", 0)
      end
  | ETernop OSubstring a b c => ("substring(" ++ p a ++ ", " ++ p b ++ ", " ++ p c ++ ")", 0)
  | EIf c a b => ("if " ++ p c ++ " then " ++ pa a 8 ++ " else " ++ p b, 9)
  | ELet e1 x e2 =>
      match find_param ab x e2 with
      | Some name => (name ++ "(" ++ p e1 ++ ")", 0)
      | None => ("let " ++ x ++ " = " ++ p e1 ++ " in " ++ p e2, 9)
      end
  | EFlatmap t e1 x b =>
      let (qs, r) := pq n ab t x b in
      (comp_open t ++ r ++ " | " ++ sep ", " ((x ++ " <- " ++ p e1) :: qs) ++ comp_close t, 0)
  | EFold l a x acc b =>
      match l, a with
      | EAtom (ANil _), EAtom (AEmptyDict dk _) =>
          match index_of dk x acc b with
          | Some s => (s, 0)
          | None => ("fold(" ++ p l ++ ", " ++ p a ++ ", (" ++ acc ++ ", " ++ x ++ ") -> " ++ p b ++ ")", 0)
          end
      | _, _ => ("fold(" ++ p l ++ ", " ++ p a ++ ", (" ++ acc ++ ", " ++ x ++ ") -> " ++ p b ++ ")", 0)
      end
  | EACFold ag a => (match ag with AGSum => "sum(" | AGCount => "count(" end ++ p a ++ ")", 0)
  | EACIFold ag a =>
      (match ag with AGMin => "min(" | AGMax => "max(" | AGUnion => "union(" | AGIntersect => "intersection(" end
         ++ p a ++ ")", 0)
  | ERecord nil => ("{}", 0)
  | ERecord l =>
      match copied_from l with
      | Some q => (q ++ "{" ++ sep ", " (List.map fst l) ++ "}", 0)
      | None => ("{" ++ sep ", " (List.map (fun f => fst f ++ ": " ++ p (snd f)) l) ++ "}", 0)
      end
  | EAccess (EAccess (ELoc x) idx) f =>
      if String.eqb idx "idx" then (x ++ "." ++ f, 0) else (x ++ "." ++ idx ++ "." ++ f, 0)
  | EAccess r f => (pa r 0 ++ "." ++ f, 0)
  | EOptMatch o d x s =>
      match remove_step e with
      | Some (d, k, v, kd) => (pa d 0 ++ "[" ++ p k ++ " -= " ++ step_val kd (p v) ++ "]", 0)
      | None =>
          match singleton LikeBag s, singleton LikeList s, s with
          | _, Some (EVar y), _ =>
              if is_empty LikeList d && String.eqb x y then ("list(" ++ p o ++ ")", 0)
              else ("match " ++ p o ++ " with none -> " ++ pa d 8 ++ " | some " ++ x ++ " -> " ++ p s, 9)
          | Some (EVar y), _, _ =>
              if is_empty LikeBag d && String.eqb x y then ("bag(" ++ p o ++ ")", 0)
              else ("match " ++ p o ++ " with none -> " ++ pa d 8 ++ " | some " ++ x ++ " -> " ++ p s, 9)
          | _, _, EVar y =>
              if String.eqb x y then (pa o 6 ++ " ?? " ++ pa d 6, 7)
              else ("match " ++ p o ++ " with none -> " ++ pa d 8 ++ " | some " ++ x ++ " -> " ++ p s, 9)
          | _, _, _ => ("match " ++ p o ++ " with none -> " ++ pa d 8 ++ " | some " ++ x ++ " -> " ++ p s, 9)
          end
      end
  | ESort LikeList a => ("sort(" ++ p a ++ ")", 0)
  | ESort _ a => ("list(" ++ p a ++ ")", 0)
  end
  end
  end

(* The qualifiers and result of a comprehension of kind t, with body e under the generator of y *)
with pq (n : nat) (ab : list abbrev) (t : collection_tag) (y : string) (e : expr) {struct n} : list string * string :=
  match n with
  | O => ([], "...")
  | S n =>
  let p := fun e => fst (pe n ab e) in
  let last := ([y ++ "' <- " ++ p e], y ++ "'") in
  match find_abbrev ab e with
  | Some _ => last
  | None =>
  match e with
  | EIf c a b => if is_empty t b then let (qs, r) := pq n ab t y a in (p c :: qs, r) else last
  | EFlatmap t' e1 x b =>
      if tag_eqb t t' then let (qs, r) := pq n ab t x b in ((x ++ " <- " ++ p e1) :: qs, r) else last
  | EOptMatch o d x b =>
      match b with
      | EVar x' => if String.eqb x x' then last
                   else if is_empty t d then let (qs, r) := pq n ab t x b in ((x ++ " <- " ++ p o) :: qs, r) else last
      | _ => if is_empty t d then let (qs, r) := pq n ab t x b in ((x ++ " <- " ++ p o) :: qs, r) else last
      end
  | _ => match singleton t e with Some r => ([], p r) | None => last end
  end
  end
  end.

(* Commands, as indented lines *)

Definition line : Type := nat * string.

Definition shift (k : nat) (ls : list line) : list line := List.map (fun l => (k + fst l, snd l)) ls.

Definition hang (h : string) (ls : list line) : list line :=
  match ls with
  | [(O, s)] => [(O, h ++ " " ++ s)]
  | _ => (O, h) :: shift 1 ls
  end.

Fixpoint semi (ls : list line) : list line :=
  match ls with
  | [] => []
  | [(k, s)] => [(k, s ++ ";")]
  | l :: ls => l :: semi ls
  end.

Fixpoint commas (l : list string) : list line :=
  match l with
  | [] => []
  | [s] => [(O, s)]
  | s :: l => (O, s ++ ",") :: commas l
  end.

Definition assign (lhs rhs : list string) : list line :=
  match lhs, rhs with
  | [l], [r] => [(O, l ++ " := " ++ r)]
  | _, _ => (O, sep ", " lhs ++ " :=") :: shift 1 (commas rhs)
  end.

Fixpoint spaces (k : nat) : string := match k with O => "" | S k => "  " ++ spaces k end.

Definition render (ls : list line) : string := sep nl (List.map (fun l => spaces (fst l) ++ snd l) ls).

Definition fuel := 200.

Definition px (ab : list abbrev) (e : expr) : string := fst (pe fuel ab (simp ab e)).

Definition op_case (e : expr) : option (expr * string) :=
  match e with
  | EBinop OEq sel (EAtom (AString s)) => Some (sel, s)
  | _ => None
  end.

(* The lets around an expression *)
Fixpoint lets (e : expr) : list (string * expr) * expr :=
  match e with
  | ELet s y e' => let (l, r) := lets e' in ((y, s) :: l, r)
  | _ => ([], e)
  end.

Definition assign_lines (ab : list abbrev) (tbls : list string) (x : string) (e : expr) : list line :=
  match e with
  | ERecord [(f, e')] =>
      match String.eqb f "idx", lets e' with
      | true, (ls, ERecord fs) =>
          app (List.map (fun l => (O, "let " ++ fst l ++ " = " ++ px ab (snd l) ++ " in")) ls)
            (assign (List.map (fun g => px ab (EAccess (EAccess (ELoc x) "idx") (fst g))) fs) (List.map (fun g => px ab (snd g)) fs))
      | _, _ => [(O, x ++ " := " ++ px ab e)]
      end
  | EBinop OCons e' (ELoc x') => if String.eqb x x' && negb (mem x tbls) then [(O, x ++ " <~ " ++ px ab e')] else [(O, x ++ " := " ++ px ab e)]
  | _ => [(O, x ++ " := " ++ px ab e)]
  end.

Definition state (ab : list abbrev) (e : expr) : string :=
  match e with
  | ERecord [(f, ERecord fs)] =>
      if String.eqb f "idx" then "{" ++ sep ", " (List.map (fun g => fst g ++ " = " ++ px ab (snd g)) fs) ++ "}"
      else px ab e
  | _ => px ab e
  end.

Fixpoint cases (sel : expr) (c : command) : list (string * command) * command :=
  match c with
  | CIf e c1 c2 =>
      match op_case e with
      | Some (sel', s) => if expr_eqb sel sel' then let (l, r) := cases sel c2 in ((s, c1) :: l, r) else ([], c)
      | None => ([], c)
      end
  | _ => ([], c)
  end.

Fixpoint pc (n : nat) (ab : list abbrev) (tbls : list string) (c : command) : list line :=
  match n with
  | O => [(O, "...")]
  | S n =>
  match c with
  | CSkip => [(O, "skip")]
  | CSeq c1 c2 => app (semi (pc n ab tbls c1)) (pc n ab tbls c2)
  | CLet e x c => (O, "let " ++ x ++ " = " ++ px ab e ++ " in") :: pc n ab tbls c
  | CLetMut e x _ _ c => (O, "let mut " ++ x ++ " = " ++ state ab e ++ " in") :: pc n ab (x :: tbls) c
  | CAssign x e => assign_lines ab tbls x e
  | CIf e c1 c2 =>
      match op_case e, cases (match op_case e with Some (sel, _) => sel | None => e end) c with
      | Some (sel, _), (cs, rest) =>
          (O, "switch " ++ px ab sel ++ ":")
            :: shift 1 (app (flat_map (fun q => hang ("'" ++ fst q ++ "':") (pc n ab tbls (snd q))) cs)
                          (match rest with CSkip => [] | _ => hang "else:" (pc n ab tbls rest) end))
      | None, _ =>
          app (hang ("if " ++ px ab e ++ " then") (pc n ab tbls c1))
            (match c2 with CSkip => [] | _ => hang "else" (pc n ab tbls c2) end)
      end
  | CForeach e x c => (O, "for " ++ x ++ " in " ++ px ab e ++ ":") :: shift 1 (pc n ab tbls c)
  end
  end.

(* Source programs *)

Fixpoint pt (n : nat) (t : type) : string * bool :=
  match n with
  | O => ("...", false)
  | S n =>
  let pta := fun t => let r := pt n t in if snd r then "(" ++ fst r ++ ")" else fst r in
  match t with
  | TInt => ("int", false) | TBool => ("bool", false) | TString => ("string", false) | TUnit => ("unit", false)
  | TOption t => ("option " ++ pta t, true)
  | TList t => ("list " ++ pta t, true)
  | TBag t => ("bag " ++ pta t, true)
  | TSet t => ("set " ++ pta t, true)
  | TDict dk k v => (match dk with Ranged => "ordered dict " | Unranged => "dict " end ++ pta k ++ " " ++ pta v, true)
  | TRecord l => ("{" ++ sep ", " (List.map (fun f => fst f ++ ": " ++ fst (pt n (snd f))) l) ++ "}", false)
  end
  end.

Fixpoint eq_attrs (r2 row : string) (p : expr) : option (list string) :=
  match p with
  | EBinop OEq (EAccess (EVar x) a) (EAccess (EVar y) b) =>
      if String.eqb x r2 && String.eqb y row && String.eqb a b then Some [a] else None
  | EBinop OAnd (EBinop OEq (EAccess (EVar x) a) (EAccess (EVar y) b)) p' =>
      if String.eqb x r2 && String.eqb y row && String.eqb a b then option_map (cons a) (eq_attrs r2 row p') else None
  | _ => None
  end.

Definition constr (ab : list abbrev) (tbl row : string) (cond : expr) : string :=
  let other := "(" ++ row ++ " => " ++ px ab cond ++ ")" in
  match cond with
  | EBinop OEq (EUnop OLength (EFlatmap LikeList (ELoc t) r2 (EIf p (EBinop OCons (EVar r2') (EAtom (ANil _)))
                                                                  (EAtom (ANil _))))) (EAtom (AInt (Zpos xH))) =>
      match eq_attrs r2 row p with
      | Some l => if String.eqb t tbl && String.eqb r2 r2' then "unique(" ++ sep ", " l ++ ")" else other
      | None => other
      end
  | EOptMatch (EAccess (EVar r) attr) (EAtom (ABool true)) k
      (EUnop ONot (EBinop OEq (EFlatmap LikeBag (EUnop OBagOfList (ELoc ref)) c
                                 (EIf (EBinop OEq (EAccess (EVar c') ref_attr) (EVar k')) _ _)) (EAtom (AEmptyBag _)))) =>
      if String.eqb r row && String.eqb c c' && String.eqb k k' then attr ++ " -> " ++ ref ++ "." ++ ref_attr else other
  | _ => other
  end.

Fixpoint scases (sel : expr) (c : scommand) : list (string * scommand) * scommand :=
  match c with
  | SIf e c1 c2 =>
      match op_case e with
      | Some (sel', s) => if expr_eqb sel sel' then let (l, r) := scases sel c2 in ((s, c1) :: l, r) else ([], c)
      | None => ([], c)
      end
  | _ => ([], c)
  end.

Fixpoint ps (n : nat) (ab : list abbrev) (tbls : list string) (c : scommand) : list line :=
  match n with
  | O => [(O, "...")]
  | S n =>
  match c with
  | SSkip => [(O, "skip")]
  | SSeq c1 c2 => app (semi (ps n ab tbls c1)) (ps n ab tbls c2)
  | SLet e x c => (O, "let " ++ x ++ " = " ++ px ab e ++ " in") :: ps n ab tbls c
  | SLetMut e x c => (O, "let mut " ++ x ++ " = " ++ px ab e ++ " in") :: ps n ab (x :: tbls) c
  | SLetConstrained x t ds c =>
      (O, "table " ++ x ++ " : list " ++ fst (pt fuel t)
            ++ match ds with
               | [] => ""
               | _ => " where " ++ sep ", " (List.map (fun d => constr ab x (fst d) (snd d)) ds)
               end ++ " in") :: ps n ab (x :: tbls) c
  | SAssign x e pol =>
      app (assign_lines ab tbls x e) (match pol with SSkip => [] | _ => hang "otherwise" (ps n ab tbls pol) end)
  | SIf e c1 c2 =>
      match op_case e, scases (match op_case e with Some (sel, _) => sel | None => e end) c with
      | Some (sel, _), (cs, rest) =>
          (O, "switch " ++ px ab sel ++ ":")
            :: shift 1 (app (flat_map (fun q => hang ("'" ++ fst q ++ "':") (ps n ab tbls (snd q))) cs)
                          (match rest with SSkip => [] | _ => hang "else:" (ps n ab tbls rest) end))
      | None, _ =>
          app (hang ("if " ++ px ab e ++ " then") (ps n ab tbls c1))
            (match c2 with SSkip => [] | _ => hang "else" (ps n ab tbls c2) end)
      end
  | SForeach e x c => (O, "for " ++ x ++ " in " ++ px ab e ++ ":") :: shift 1 (ps n ab tbls c)
  end
  end.

Definition print_command (ab : list abbrev) (c : command) : string := render (pc fuel ab [] c).

Definition print_scommand (ab : list abbrev) (c : scommand) : string := render (ps fuel ab [] c).
