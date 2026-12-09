(* Constructor-view strategy from tutorial/proofs/t08_tree/t08_tree_extra.v.
   The Leftmost relation mirrors examples/tree-model, specialized to integers. *)
From refinedc.typing Require Import typing.
Inductive Tree := empty | branch (left : Tree) (key : Z) (right : Tree).
Global Instance inhabited_Tree : Inhabited Tree := populate empty.
Definition view (t : Tree) : option (Tree * Z * Tree) :=
 match t with empty => None | branch l k r => Some (l,k,r) end.
Global Instance simpl_view_none t : SimplBoth (view t = None) (t = empty).
Proof. split; destruct t; naive_solver. Qed.
Definition simpl_none_view t := simpl_both_sym (=) (simpl_view_none t).
Global Existing Instance simpl_none_view.
Global Instance simpl_view_some t l k r : SimplBoth (view t = Some (l,k,r)) (t = branch l k r).
Proof. split; destruct t; naive_solver. Qed.
Definition simpl_some_view t l k r := simpl_both_sym (=) (simpl_view_some t l k r).
Global Existing Instance simpl_some_view.
Fixpoint first (fallback : Z) (t : Tree) : Z :=
 match t with empty => fallback | branch l k _ => first k l end.
Inductive Leftmost : Z -> Tree -> Z -> Prop :=
 | leftmost_empty fallback : Leftmost fallback empty fallback
 | leftmost_branch fallback key result left right :
     Leftmost key left result -> Leftmost fallback (branch left key right) result.
Lemma leftmost_eq_first fallback result tree : Leftmost fallback tree result -> result = first fallback tree.
Proof. induction 1; simpl; done. Qed.
Lemma first_is_leftmost fallback tree : Leftmost fallback tree (first fallback tree).
Proof. revert fallback. induction tree; intros; simpl; constructor; auto. Qed.
Lemma leftmost_iff fallback result tree : Leftmost fallback tree result <-> result = first fallback tree.
Proof. split; [apply leftmost_eq_first|intros ->; apply first_is_leftmost]. Qed.
