Require Import fiat2.Language fiat2.Value fiat2.Interpret.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString.
From Stdlib Require Import String List.
Import ListNotations.
Open Scope string_scope.

(* Running a program on a list of queries, for the examples' test runs: the store starts with an empty
   output list, and the answers come back in the order they were emitted *)

Definition vstr (s : string) : value := VString s.

Definition vsome (s : string) : value := VOption (Some (VString s)).

Definition vnone : value := VOption None.

Definition vrec (l : list (string * value)) : value := VRecord (record_sort l).

Definition vbag (l : list value) : value := VBag (list_to_bag l).

Definition vset (l : list value) : value := VSet (list_to_set l).

Definition outputs (c : command) (qs : list value) : list value :=
  match map.get (interp_command (locals := SortedListString.map value) (map.put map.empty "out" (VList nil))
                   (map.put map.empty "queries" (VList qs)) c) "out" with
  | Some (VList l) => rev l
  | _ => nil
  end.

(* An answer of an example with several kinds of answers: a record with a field for each kind, f holding
   the answer and the others their empty values *)
Definition answer (fs : list (string * expr)) (f : string) (e : expr) : expr :=
  ERecord (List.map (fun '(g, d) => (g, if String.eqb g f then e else d)) fs).

Definition vanswer (fs : list (string * value)) (f : string) (v : value) : value :=
  vrec (List.map (fun '(g, d) => (g, if String.eqb g f then v else d)) fs).
