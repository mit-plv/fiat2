Require Import fiat2.Language fiat2.FlatmapForms fiat2.index.GridIndex.
From Stdlib Require Import String List ZArith.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(* The rows within a radius of a point read from the 2x2 cells around it when the cells are at least twice the
   radius wide, and left as a scan when they are not *)
Definition pts := ELoc "pts".

Definition within (r : Z) := flatmap_filter_bag (EUnop OBagOfList pts) "p" (near_cond "p" "x" "y" (EVar "qx") (EVar "qy") r) "p" None None.

Definition cells_of (cs : Z) := fun (_ _ : string) (_ : expr) => Some cs.

Example near_probed : near_head (cells_of 20) (within 10) = near_probe "x" "y" 20 pts "p" (EVar "qx") (EVar "qy") 10 None None.
Proof. reflexivity. Qed.

Example near_too_wide : near_head (cells_of 15) (within 10) = within 10.
Proof. reflexivity. Qed.

Example near_no_grid : near_head (fun _ _ _ => None) (within 10) = within 10.
Proof. reflexivity. Qed.
