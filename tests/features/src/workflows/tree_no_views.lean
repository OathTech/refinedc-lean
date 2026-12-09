import RefinedC.Typing

namespace feature_suite.src.workflows.shape_tree_no_views.tree_no_views
open RefinedC.Caesium RefinedC.Lithium

/-- A finite, owned binary tree. Keys need not be ordered. -/
inductive Tree where
  | empty : Tree
  | branch : Tree → Int → Tree → Tree
export Tree (empty branch)

instance : Inhabited Tree := ⟨empty⟩

/-- Connect the recursive model to the nullable C representation. -/
def view : Tree → Option (Tree × Int × Tree)
  | empty => none
  | branch left key right => some (left, key, right)

/-- Follow left children, using the last key seen (or the supplied fallback). -/
def first (fallback : Int) : Tree → Int
  | empty => fallback
  | branch left key _ => first key left

/-- An inductive specification consumed by the two rc::lemmas below. -/
inductive Leftmost : Int → Tree → Int → Prop
  | empty (fallback : Int) : Leftmost fallback Tree.empty fallback
  | branch {fallback key result : Int} {left right : Tree} :
      Leftmost key left result → Leftmost fallback (Tree.branch left key right) result

theorem leftmost_empty (fallback : Int) : Leftmost fallback empty fallback :=
  Leftmost.empty fallback

theorem leftmost_branch {fallback key result : Int} {left right : Tree}
    (h : Leftmost key left result) : Leftmost fallback (branch left key right) result :=
  Leftmost.branch h

theorem leftmost_eq_first {fallback result : Int} {tree : Tree}
    (h : Leftmost fallback tree result) : result = first fallback tree := by
  induction h with
  | empty => rfl
  | branch _ ih => exact ih

theorem first_is_leftmost (fallback : Int) (tree : Tree) :
    Leftmost fallback tree (first fallback tree) := by
  induction tree generalizing fallback with
  | empty => exact Leftmost.empty fallback
  | branch left key right ih _ => exact Leftmost.branch (ih key)

/-- The relational postcondition determines exactly the executable model result. -/
theorem leftmost_iff (fallback result : Int) (tree : Tree) :
    Leftmost fallback tree result ↔ result = first fallback tree := by
  constructor
  · exact leftmost_eq_first
  · intro h
    rw [h]
    exact first_is_leftmost fallback tree

end feature_suite.src.workflows.shape_tree_no_views.tree_no_views
