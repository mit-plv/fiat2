(* A typechecked program as an OCaml module: init () makes its tables, and step runs its loop body on one
   query, passing each answer to emit. The conversions from and to the extracted values go in a separate module,
   used only for checking. *)

open Extracted

let sprintf = Printf.sprintf

exception Unsupported of string

let unsupported s = raise (Unsupported s)

(* Each type used as an element or a key has a module Kn, with its map Mn and set Sn *)
let keys : (type0 * int) list ref = ref []

let decls : string list ref = ref []

let rec ty t =
  match t with
  | TInt -> "int"
  | TBool -> "bool"
  | TString -> "string"
  | TUnit -> "unit"
  | TOption t -> sprintf "(%s) option" (ty t)
  | TList t -> sprintf "(%s) list" (ty t)
  | TRecord [] -> "unit"
  | TRecord [ (_, t) ] -> ty t
  | TRecord fs -> sprintf "(%s)" (String.concat " * " (List.map (fun (_, t) -> ty t) fs))
  | TSet t -> set t ^ ".t"
  | TBag t -> sprintf "int %s.t" (map t)
  | TDict (_, k, v) -> sprintf "(%s) %s.t" (ty v) (map k)

and key t =
  match List.assoc_opt t !keys with
  | Some n -> n
  | None ->
      let c = cmp t and tt = ty t in
      let n = List.length !keys in
      keys := (t, n) :: !keys;
      decls := sprintf "module K%d = struct type t = %s let compare = %s end\nmodule M%d = Map.Make (K%d)\nmodule S%d = Set.Make (K%d)\n"
                 n tt c n n n n :: !decls;
      n

and map t = sprintf "M%d" (key t)

and set t = sprintf "S%d" (key t)

and cmp t =
  match t with
  | TInt -> "Int.compare"
  | TBool -> "Bool.compare"
  | TString -> "String.compare"
  | TUnit -> "(fun () () -> 0)"
  | TOption t -> sprintf "(Rt.cmp_option %s)" (cmp t)
  | TList t -> sprintf "(Rt.cmp_list %s)" (cmp t)
  | TRecord [] -> cmp TUnit
  | TRecord [ (_, t) ] -> cmp t
  | TRecord fs ->
      let n = List.length fs in
      let vars p = String.concat ", " (List.init n (sprintf "%s%d" p)) in
      let rec lex i = function
        | [] -> "0"
        | [ (_, t) ] -> sprintf "%s a%d b%d" (cmp t) i i
        | (_, t) :: fs -> sprintf "(match %s a%d b%d with 0 -> %s | c -> c)" (cmp t) i i (lex (i + 1) fs)
      in
      sprintf "(fun (%s) (%s) -> %s)" (vars "a") (vars "b") (lex 0 fs)
  | TSet t -> set t ^ ".compare"
  | TBag t -> sprintf "(%s.compare Int.compare)" (map t)
  | TDict (_, k, v) -> sprintf "(%s.compare %s)" (map k) (cmp v)

let eq t a b =
  match t with
  | TInt | TBool | TString | TUnit -> sprintf "(%s = %s)" a b
  | _ -> sprintf "(%s %s %s = 0)" (cmp t) a b

let elem t = match t with TList t | TBag t | TSet t -> t | _ -> unsupported "not a collection"

let fields t = match t with TRecord fs -> fs | _ -> unsupported "not a record"

type ctx = { store : (string * type0) list; env : (string * type0) list }

let type_of c e = match synth c.store c.env e with Success (t, _) -> t | Failure _ -> unsupported "ill-typed"

let var x = "v_" ^ x

(* The free variables of e *)
let rec free e =
  match e with
  | EVar x -> [ x ]
  | ELoc _ | EAtom _ -> []
  | EUnop (_, a) | EACFold (_, a) | EACIFold (_, a) | EAccess (a, _) | ESort (_, a) -> free a
  | EBinop (_, a, b) -> free a @ free b
  | ETernop (_, a, b, d) | EIf (a, b, d) -> free a @ free b @ free d
  | ELet (a, x, b) | EFlatmap (_, a, x, b) -> free a @ List.filter (( <> ) x) (free b)
  | EFold (a, b, x, y, d) -> free a @ free b @ List.filter (fun z -> z <> x && z <> y) (free d)
  | ERecord l -> List.concat_map (fun (_, a) -> free a) l
  | EOptMatch (a, b, x, d) -> free a @ free b @ List.filter (( <> ) x) (free d)

(* Every variable of e, free or bound *)
let rec names e =
  match e with
  | ELet (a, x, b) | EFlatmap (_, a, x, b) -> x :: (names a @ names b)
  | EFold (a, b, x, y, d) -> x :: y :: (names a @ names b @ names d)
  | EOptMatch (a, b, x, d) -> x :: (names a @ names b @ names d)
  | EUnop (_, a) | EACFold (_, a) | EACIFold (_, a) | EAccess (a, _) | ESort (_, a) -> names a
  | EBinop (_, a, b) -> names a @ names b
  | ETernop (_, a, b, d) | EIf (a, b, d) -> names a @ names b @ names d
  | ERecord l -> List.concat_map (fun (_, a) -> names a) l
  | EVar x -> [ x ]
  | ELoc _ | EAtom _ -> []

(* e with s replaced by r wherever no binder rebinds a variable of vs, the free variables of s *)
let rec replace s r vs e =
  if e = s then r
  else
    let go = replace s r vs in
    let under xs b = if List.exists (fun x -> List.mem x vs) xs then b else go b in
    match e with
    | EVar _ | ELoc _ | EAtom _ -> e
    | EUnop (o, a) -> EUnop (o, go a)
    | EBinop (o, a, b) -> EBinop (o, go a, go b)
    | ETernop (o, a, b, d) -> ETernop (o, go a, go b, go d)
    | EIf (a, b, d) -> EIf (go a, go b, go d)
    | ELet (a, x, b) -> ELet (go a, x, under [ x ] b)
    | EFlatmap (t, a, x, b) -> EFlatmap (t, go a, x, under [ x ] b)
    | EFold (a, b, x, y, d) -> EFold (go a, go b, x, y, under [ x; y ] d)
    | EACFold (g, a) -> EACFold (g, go a)
    | EACIFold (g, a) -> EACIFold (g, go a)
    | ERecord l -> ERecord (List.map (fun (f, a) -> (f, go a)) l)
    | EAccess (a, f) -> EAccess (go a, f)
    | EOptMatch (a, b, x, d) -> EOptMatch (go a, go b, x, under [ x ] d)
    | ESort (t, a) -> ESort (t, go a)

let loc x = "s_" ^ x

let atom a =
  match a with
  | AInt n -> if n < 0 then sprintf "(%d)" n else string_of_int n
  | ABool b -> string_of_bool b
  | AString s -> sprintf "%S" s
  | ANil _ -> "[]"
  | ANone _ -> "None"
  | AEmptyDict (_, Some (k, _)) -> map k ^ ".empty"
  | AEmptyBag (Some t) -> map t ^ ".empty"
  | AEmptySet (Some t) -> set t ^ ".empty"
  | AUnit -> "()"
  | AEmptyDict (_, None) | AEmptyBag None | AEmptySet None -> unsupported "unannotated empty"

let rec expr c e =
  match e with
  | EVar x -> var x
  | ELoc x -> sprintf "(!%s)" (loc x)
  | EAtom a -> atom a
  | EUnop (o, e1) -> unop c o e1
  | EBinop (o, e1, e2) -> binop c o e1 e2
  | ETernop (o, e1, e2, e3) -> ternop c o e1 e2 e3
  | EIf (e1, e2, e3) -> sprintf "(if %s then %s else %s)" (expr c e1) (expr c e2) (expr c e3)
  | ELet (e1, x, e2) ->
      sprintf "(let %s = %s in %s)" (var x) (expr c e1) (expr { c with env = (x, type_of c e1) :: c.env } e2)
  | EFlatmap (tag, e1, x, e2) ->
      let t = elem (type_of c e1) and r = elem (type_of c e) in
      let b = expr { c with env = (x, t) :: c.env } e2 in
      (match tag with
       | LikeList -> sprintf "(List.concat_map (fun %s -> %s) %s)" (var x) b (expr c e1)
       | LikeBag ->
           if computed e1 then
             sprintf "(List.fold_left (fun acc %s -> %s.union (fun _ a b -> Some (a + b)) acc %s) %s.empty %s)" (var x)
               (map r) b (map r) (bag_list c e1)
           else
             sprintf "(%s.fold (fun %s n acc -> %s.union (fun _ a b -> Some (a + b)) acc (%s.map (fun k -> k * n) %s)) %s %s.empty)"
               (map t) (var x) (map r) (map r) b (expr c e1) (map r)
       | LikeSet ->
           if computed e1 then
             sprintf "(List.fold_left (fun acc %s -> %s.union acc %s) %s.empty %s)" (var x) (set r) b (set r) (set_list c e1)
           else sprintf "(%s.fold (fun %s acc -> %s.union acc %s) %s %s.empty)" (set t) (var x) (set r) b (expr c e1) (set r))
  | EFold (e1, e2, x, y, e3) ->
      if x = y then unsupported "fold binding one name twice";
      let c' = { c with env = (y, type_of c e2) :: (x, elem (type_of c e1)) :: c.env } in
      sprintf "(List.fold_left (fun %s %s -> %s) %s (List.rev %s))" (var y) (var x) (expr c' e3) (expr c e2) (expr c e1)
  | EACFold (ag, e1) ->
      let m = map (elem (type_of c e1)) in
      if computed e1 then
        match ag with
        | AGSum -> sprintf "(List.fold_left ( + ) 0 %s)" (bag_list c e1)
        | AGCount -> sprintf "(List.length %s)" (bag_list c e1)
      else (
        match ag with
        | AGSum -> sprintf "(%s.fold (fun v n s -> s + v * n) %s 0)" m (expr c e1)
        | AGCount -> sprintf "(%s.fold (fun _ n s -> s + n) %s 0)" m (expr c e1))
  | EACIFold (ag, e1) ->
      let t = elem (type_of c e1) in
      (match ag with
       | (AGMin | AGMax) when computed e1 ->
           sprintf "(Rt.extreme %s %s %s)" (cmp t) (if ag = AGMin then "1" else "-1") (set_list c e1)
       | AGMin -> sprintf "(%s.min_elt_opt %s)" (set t) (expr c e1)
       | AGMax -> sprintf "(%s.max_elt_opt %s)" (set t) (expr c e1)
       | AGUnion | AGIntersect ->
           let f = match ag with AGUnion -> "union" | _ -> "inter" in
           sprintf "(match %s.elements %s with [] -> None | a :: l -> Some (List.fold_left %s.%s a l))"
             (set t) (expr c e1) (set (elem t)) f)
  | ERecord l ->
      (match fields (type_of c e) with
       | [] -> "()"
       | fs -> sprintf "(%s)" (String.concat ", " (List.map (fun (f, _) -> expr c (List.assoc f l)) fs)))
  | EAccess (e1, f) ->
      let fs = fields (type_of c e1) in
      if List.length fs = 1 then expr c e1
      else
        sprintf "(match %s with (%s) -> f)" (expr c e1)
          (String.concat ", " (List.map (fun (g, _) -> if g = f then "f" else "_") fs))
  | EOptMatch (e1, e2, x, e3) -> (
      let t = match type_of c e1 with TOption t -> t | _ -> unsupported "not an option" in
      let c' = { c with env = (x, t) :: c.env } in
      (* A match on a lookup that leaves the dictionary alone when absent, and otherwise deletes or replaces
         that entry, walks it once, as an update *)
      match e1 with
      | EBinop (OLookup, d, k) when e2 = d && removal c' d k x e3 <> None ->
          let kt = match type_of c d with TDict (_, kt, _) -> kt | _ -> unsupported "not a dict" in
          sprintf "(%s.update %s (function None -> None | Some %s -> %s) %s)" (map kt) (expr c k) (var x)
            (Option.get (removal c' d k x e3)) (expr c d)
      | _ -> sprintf "(match %s with None -> %s | Some %s -> %s)" (expr c e1) (expr c e2) (var x) (expr c' e3))
  | ESort (tag, e1) ->
      let t = elem (type_of c e1) in
      (match tag with
       | LikeList -> sprintf "(List.stable_sort %s %s)" (cmp t) (expr c e1)
       | LikeBag when computed e1 -> sprintf "(List.stable_sort %s %s)" (cmp t) (bag_list c e1)
       | LikeBag -> sprintf "(List.concat_map (fun (v, n) -> List.init n (fun _ -> v)) (%s.bindings %s))" (map t) (expr c e1)
       | LikeSet when computed e1 -> sprintf "(List.sort_uniq %s %s)" (cmp t) (set_list c e1)
       | LikeSet -> sprintf "(%s.elements %s)" (set t) (expr c e1))

(* The new entry of d at k as an option, None when e deletes it, when e is a let or a branch over deletes and inserts
   of d at k, under no binder of a variable of d or k *)
and removal c d k x e =
  let vs = free d @ free k in
  match e with
  | EBinop (ODelete, d', k') when d' = d && k' = k -> Some "None"
  | ETernop (OInsert, d', k', v) when d' = d && k' = k -> Some (sprintf "(Some %s)" (expr c v))
  | EIf (b, e1, e2) -> (
      match removal c d k x e1, removal c d k x e2 with
      | Some a, Some b' -> Some (sprintf "(if %s then %s else %s)" (expr c b) a b')
      | _ -> None)
  | ELet (e1, y, e2) when not (List.mem y vs) ->
      Option.map (sprintf "(let %s = %s in %s)" (var y) (expr c e1))
        (removal { c with env = (y, type_of c e1) :: c.env } d k x e2)
  | _ -> None

(* The representation rule: a bag or set computed only to be iterated, by a flatmap, a sort, an aggregate or
   a conversion to a set, is generated as a list of its elements, a bag's each as many times as it counts, a
   set's perhaps repeated, which a union absorbs; one stored, emitted or compared stays a tree *)
and computed e =
  match e with
  | ELet (_, _, e2) -> computed e2
  | EFlatmap _
  | EUnop ((ODictValues | OBagOfList | OSetOfList | OSetOfBag), _)
  | EBinop ((OBagInsert | OSetInsert), _, _)
  | EAtom (AEmptyBag _ | AEmptySet _) ->
      true
  | EIf (_, a, b) | EOptMatch (_, a, _, b) -> computed a || computed b
  | _ -> false

and branches c f e2 x e3 e1 =
  match type_of c e1 with
  | TOption t -> sprintf "(match %s with None -> %s | Some %s -> %s)" (expr c e1) (f c e2) (var x) (f { c with env = (x, t) :: c.env } e3)
  | _ -> unsupported "not an option"

and bag_list c e =
  match e with
  | EAtom (AEmptyBag _) -> "[]"
  | EBinop (OBagInsert, b, v) -> sprintf "(%s :: %s)" (expr c v) (bag_list c b)
  | EUnop (OBagOfList, l) -> expr c l
  | EUnop (ODictValues, d) -> (
      match type_of c d with
      | TDict (_, k, _) -> sprintf "(%s.fold (fun _ v l -> v :: l) %s [])" (map k) (expr c d)
      | _ -> unsupported "not a dict")
  | EFlatmap (LikeBag, e1, x, e2) ->
      sprintf "(List.concat_map (fun %s -> %s) %s)" (var x)
        (bag_list { c with env = (x, elem (type_of c e1)) :: c.env } e2)
        (bag_list c e1)
  | EIf (e1, e2, e3) -> sprintf "(if %s then %s else %s)" (expr c e1) (bag_list c e2) (bag_list c e3)
  | ELet (e1, x, e2) -> sprintf "(let %s = %s in %s)" (var x) (expr c e1) (bag_list { c with env = (x, type_of c e1) :: c.env } e2)
  | EOptMatch (e1, e2, x, e3) -> branches c bag_list e2 x e3 e1
  | _ -> sprintf "(%s.fold (fun v n l -> Rt.repeat v n l) %s [])" (map (elem (type_of c e))) (expr c e)

and set_list c e =
  match e with
  | EAtom (AEmptySet _) -> "[]"
  | EBinop (OSetInsert, s, v) -> sprintf "(%s :: %s)" (expr c v) (set_list c s)
  | EUnop (OSetOfList, l) -> expr c l
  | EUnop (OSetOfBag, b) -> bag_list c b
  | EFlatmap (LikeSet, e1, x, e2) ->
      sprintf "(List.concat_map (fun %s -> %s) %s)" (var x)
        (set_list { c with env = (x, elem (type_of c e1)) :: c.env } e2)
        (set_list c e1)
  | EIf (e1, e2, e3) -> sprintf "(if %s then %s else %s)" (expr c e1) (set_list c e2) (set_list c e3)
  | ELet (e1, x, e2) -> sprintf "(let %s = %s in %s)" (var x) (expr c e1) (set_list { c with env = (x, type_of c e1) :: c.env } e2)
  | EOptMatch (e1, e2, x, e3) -> branches c set_list e2 x e3 e1
  | _ -> sprintf "(%s.elements %s)" (set (elem (type_of c e))) (expr c e)

and unop c o e1 =
  let x = expr c e1 and t = type_of c e1 in
  match o with
  | ONeg -> sprintf "(- %s)" x
  | ONot -> sprintf "(not %s)" x
  | OLength -> sprintf "(List.length %s)" x
  | OLengthString -> sprintf "(String.length %s)" x
  | OStringOfInt -> sprintf "(string_of_int %s)" x
  | OSome -> sprintf "(Some %s)" x
  | ODictValues ->
      (match t with
       | TDict (_, k, v) -> sprintf "(%s.fold (fun _ v b -> %s.update v Rt.incr b) %s %s.empty)" (map k) (map v) x (map v)
       | _ -> unsupported "not a dict")
  | OSetOfBag when computed e1 -> sprintf "(%s.of_list %s)" (set (elem t)) (bag_list c e1)
  | OSetOfBag -> sprintf "(%s.fold (fun v _ s -> %s.add v s) %s %s.empty)" (map (elem t)) (set (elem t)) x (set (elem t))
  | OBagOfList -> sprintf "(List.fold_left (fun b v -> %s.update v Rt.incr b) %s.empty %s)" (map (elem t)) (map (elem t)) x
  | OSetOfList -> sprintf "(%s.of_list %s)" (set (elem t)) x
  | OSetSize -> sprintf "(%s.cardinal %s)" (set (elem t)) x
  | ODictMinKey ->
      (match t with
       | TDict (_, k, _) -> sprintf "(Option.map fst (%s.min_binding_opt %s))" (map k) x
       | _ -> unsupported "not a dict")
  | OTrigrams -> sprintf "(Rt.trigrams %s)" x

and binop c o e1 e2 =
  let x = expr c e1 and y = expr c e2 in
  let key () = match type_of c e1 with TDict (_, k, _) -> map k | _ -> unsupported "not a dict" in
  match o with
  | OPlus -> sprintf "(%s + %s)" x y
  | OMinus -> sprintf "(%s - %s)" x y
  | OTimes -> sprintf "(%s * %s)" x y
  | ODiv -> sprintf "(Rt.div %s %s)" x y
  | OMod -> sprintf "(Rt.modulo %s %s)" x y
  | OAnd -> sprintf "(%s && %s)" x y
  | OOr -> sprintf "(%s || %s)" x y
  | OConcat -> sprintf "(%s @ %s)" x y
  | OConcatString -> sprintf "(%s ^ %s)" x y
  | OLess -> sprintf "(%s < %s)" x y
  | OEq when (match e2 with EAtom (AEmptyBag _ | AEmptySet _ | AEmptyDict _) -> true | _ -> false) ->
      (match type_of c e1 with
       | TBag t | TDict (_, t, _) -> sprintf "(%s.is_empty %s)" (map t) x
       | TSet t -> sprintf "(%s.is_empty %s)" (set t) x
       | t -> eq t x y)
  | OEq -> eq (type_of c e1) x y
  | OCons -> sprintf "(%s :: %s)" x y
  | ORange -> sprintf "(Rt.range %s %s)" x y
  | OBagInsert -> sprintf "(%s.update %s Rt.incr %s)" (map (elem (type_of c e1))) y x
  (* Taking one element away is a decrement *)
  | OBagDiff when (match e2 with EBinop (OBagInsert, EAtom (AEmptyBag _), _) -> true | _ -> false) -> (
      match e2 with
      | EBinop (OBagInsert, _, v) -> sprintf "(%s.update %s (Rt.decr 1) %s)" (map (elem (type_of c e1))) (expr c v) x
      | _ -> assert false)
  | OBagDiff -> sprintf "(%s.fold (fun v k b -> %s.update v (Rt.decr k) b) %s %s)" (map (elem (type_of c e1))) (map (elem (type_of c e1))) y x
  | OSetInsert -> sprintf "(%s.add %s %s)" (set (elem (type_of c e1))) y x
  | OSetUnion -> sprintf "(%s.union %s %s)" (set (elem (type_of c e1))) x y
  | OSetIntersect -> sprintf "(%s.inter %s %s)" (set (elem (type_of c e1))) x y
  | OSetDiff -> sprintf "(%s.diff %s %s)" (set (elem (type_of c e1))) x y
  | OSetMem -> sprintf "(%s.mem %s %s)" (set (elem (type_of c e1))) y x
  | OLookup -> sprintf "(%s.find_opt %s %s)" (key ()) y x
  | ODelete -> sprintf "(%s.remove %s %s)" (key ()) y x
  | OStrContains -> sprintf "(Rt.contains %s %s)" x y
  | OWords -> sprintf "(Rt.words %s %s)" x y

and ternop c o e1 e2 e3 =
  match o, type_of c e1 with
  (* An insert whose value looks up the same key in the same dictionary walks it once, as an update *)
  | OInsert, TDict (_, k, v) ->
      let o =
        let ns = names e3 in
        let rec fresh x = if List.mem x ns then fresh (x ^ "'") else x in
        fresh "_old"
      in
      let e3' = replace (EBinop (OLookup, e1, e2)) (EVar o) (free e1 @ free e2) e3 in
      if e3' = e3 then sprintf "(%s.add %s %s %s)" (map k) (expr c e2) (expr c e3) (expr c e1)
      else
        sprintf "(%s.update %s (fun %s -> Some %s) %s)" (map k) (expr c e2) (var o)
          (expr { c with env = (o, TOption v) :: c.env } e3')
          (expr c e1)
  | OSubstring, _ -> unsupported "OSubstring"
  | ODictRange, TDict (_, k, _) ->
      sprintf "(Rt.dict_range %s.split %s.add %s %s %s)" (map k) (map k) (expr c e1) (expr c e2) (expr c e3)
  | ODictRangeDelete, TDict (_, k, _) ->
      sprintf "(Rt.dict_range_delete %s.split %s.add %s.union %s.empty %s %s %s)" (map k) (map k) (map k) (map k)
        (expr c e1) (expr c e2) (expr c e3)
  | _ -> unsupported "not a dict"

let indent n = String.make (2 * n) ' '

let rec cmd c n k =
  match k with
  | CSkip -> "()"
  | CSeq (k1, k2) -> sprintf "%s;\n%s%s" (cmd c n k1) (indent n) (cmd c n k2)
  | CLet (e, x, k) ->
      sprintf "(let %s = %s in\n%s%s)" (var x) (expr c e) (indent n) (cmd { c with env = (x, type_of c e) :: c.env } n k)
  | CLetMut (e, x, _, _, k) ->
      sprintf "(let %s = ref %s in\n%s%s)" (loc x) (expr c e) (indent n) (cmd { c with store = (x, type_of c e) :: c.store } n k)
  | CAssign ("out", EBinop (OCons, e, ELoc "out")) -> sprintf "emit %s" (expr c e)
  | CAssign ("out", _) -> unsupported "a write to out other than adding an answer"
  | CAssign (x, e) -> sprintf "%s := %s" (loc x) (expr c e)
  | CIf (e, k1, k2) ->
      sprintf "if %s then begin\n%s%s\n%send else begin\n%s%s\n%send" (expr c e) (indent (n + 1)) (cmd c (n + 1) k1)
        (indent n) (indent (n + 1)) (cmd c (n + 1) k2) (indent n)
  | CForeach (e, x, k) ->
      sprintf "List.iter (fun %s ->\n%s%s)\n%s%s" (var x) (indent (n + 1))
        (cmd { c with env = (x, elem (type_of c e)) :: c.env } (n + 1) k) (indent (n + 1)) (expr c e)

(* Conversions from and to the extracted values, for checking against the interpreter's runs *)
let rec of_value t =
  let v = "Extracted.V" in
  match t with
  | TInt -> sprintf "(function %sInt n -> n | _ -> assert false)" v
  | TBool -> sprintf "(function %sBool b -> b | _ -> assert false)" v
  | TString -> sprintf "(function %sString s -> s | _ -> assert false)" v
  | TUnit | TRecord [] -> "(fun _ -> ())"
  | TOption t -> sprintf "(function %sOption o -> Option.map %s o | _ -> assert false)" v (of_value t)
  | TList t -> sprintf "(function %sList l -> List.map %s l | _ -> assert false)" v (of_value t)
  | TRecord fs ->
      let i = List.mapi (fun i (_, t) -> (i, t)) fs in
      sprintf "(function %sRecord [%s] -> (%s) | _ -> assert false)" v
        (String.concat "; " (List.map (fun (i, _) -> sprintf "(_, a%d)" i) i))
        (String.concat ", " (List.map (fun (i, t) -> sprintf "%s a%d" (of_value t) i) i))
  | TSet t -> sprintf "(function %sSet l -> %s.of_list (List.map %s l) | _ -> assert false)" v (set t) (of_value t)
  | TBag t ->
      sprintf "(function %sBag l -> List.fold_left (fun b (v, n) -> %s.add (%s v) n b) %s.empty l | _ -> assert false)"
        v (map t) (of_value t) (map t)
  | TDict (_, k, w) ->
      sprintf "(function %sDict l -> List.fold_left (fun d (k, v) -> %s.add (%s k) (%s v) d) %s.empty l | _ -> assert false)"
        v (map k) (of_value k) (of_value w) (map k)

let rec to_value t =
  let v = "Extracted.V" in
  match t with
  | TInt -> sprintf "(fun n -> %sInt n)" v
  | TBool -> sprintf "(fun b -> %sBool b)" v
  | TString -> sprintf "(fun s -> %sString s)" v
  | TUnit -> sprintf "(fun () -> %sUnit)" v
  | TRecord [] -> sprintf "(fun () -> %sRecord [])" v
  | TOption t -> sprintf "(fun o -> %sOption (Option.map %s o))" v (to_value t)
  | TList t -> sprintf "(fun l -> %sList (List.map %s l))" v (to_value t)
  | TRecord fs ->
      let i = List.mapi (fun i (f, t) -> (i, f, t)) fs in
      sprintf "(fun (%s) -> %sRecord [%s])" (String.concat ", " (List.map (fun (i, _, _) -> sprintf "a%d" i) i)) v
        (String.concat "; " (List.map (fun (i, f, t) -> sprintf "(%S, %s a%d)" f (to_value t) i) i))
  | TSet t -> sprintf "(fun s -> %sSet (List.map %s (%s.elements s)))" v (to_value t) (set t)
  | TBag t -> sprintf "(fun b -> %sBag (List.map (fun (v, n) -> (%s v, n)) (%s.bindings b)))" v (to_value t) (map t)
  | TDict (_, k, w) ->
      sprintf "(fun d -> %sDict (List.map (fun (k, v) -> (%s k, %s v)) (%s.bindings d)))" v (to_value k) (to_value w) (map k)

(* The tables a program declares, around its loop over the queries *)
let rec split c k =
  match k with
  | CLetMut (e, x, _, _, k) ->
      let ts, q, body = split { c with store = (x, type_of c e) :: c.store } k in
      ((x, expr c e) :: ts, q, body)
  | CForeach (EVar "queries", q, body) -> ([], q, (c, body))
  | _ -> unsupported "not a loop over the queries"

(* The program's module, with the types of its queries and answers, and the module converting them from and to
   the extracted values *)
let program (gstore : (string * type0) list) (genv : (string * type0) list) (k : command) : string * string =
  keys := [];
  decls := [];
  let elem_of x g = match List.assoc_opt x g with Some (TList t) -> t | _ -> unsupported ("no list " ^ x) in
  let qt = elem_of "queries" genv and at = elem_of "out" gstore in
  let types = sprintf "type query = %s\n\ntype answer = %s\n" (ty qt) (ty at) in
  let ts, q, (c, body) = split { store = gstore; env = genv } k in
  let names = sprintf "(%s)" (String.concat ", " (List.map (fun (x, _) -> loc x) ts)) in
  let init =
    sprintf "let init () =\n%s  %s\n" (String.concat "" (List.map (fun (x, e) -> sprintf "  let %s = ref %s in\n" (loc x) e) ts)) names
  in
  let step =
    sprintf "let step %s (%s : query) (emit : answer -> unit) =\n  %s\n" names (var q)
      (cmd { c with env = (q, qt) :: c.env } 1 body)
  in
  let conv =
    sprintf "let query_of_value = %s\n\nlet value_of_query = %s\n\nlet value_of_answer = %s\n\n\
             let run qs =\n  let st = init () and out = ref [] in\n\
             \  List.iter (fun q -> step st (query_of_value q) (fun a -> out := value_of_answer a :: !out)) qs;\n\
             \  List.rev !out\n" (of_value qt) (to_value qt) (to_value at)
  in
  (String.concat "\n" [ String.concat "\n" (List.rev !decls); types; init; step ], conv)
