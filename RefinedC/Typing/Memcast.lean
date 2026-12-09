import RefinedC.Typing.TypeBase
import RefinedC.Iris.IntType

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:315–365 (BSD).
The generic memcast laws retain arbitrary value predicates and all three compatibility modes. They need no ghost-state class.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors}

theorem mem_cast_compat_id (P : val → IProp GF) (v : val) (ot : op_type)
    (st : gset addr × heap_state) (mt : MemcastCompat)
    (h : P v ⊢ ⌜mem_cast_id v ot⌝) :
    P v ⊢ match mt with
      | .MCNone => True
      | .MCCopy => P (mem_cast v ot st)
      | .MCId => ⌜mem_cast_id v ot⌝ := by
  iintro H
  ihave %hm := h $$ H
  cases mt with
  | MCNone => itrivial
  | MCCopy => rw [hm]; iexact H
  | MCId => exact pure_intro hm

theorem mem_cast_compat_Untyped (P : val → IProp GF) (v : val) (ot : op_type)
    (st : gset addr × heap_state) (mt : MemcastCompat)
    (h : (match ot with | UntypedOp _ => False | _ => True) →
      P v ⊢ match mt with
        | .MCNone => True
        | .MCCopy => P (mem_cast v ot st)
        | .MCId => ⌜mem_cast_id v ot⌝) :
    P v ⊢ match mt with
      | .MCNone => True
      | .MCCopy => P (mem_cast v ot st)
      | .MCId => ⌜mem_cast_id v ot⌝ := by
  cases mt <;> cases ot
  all_goals first | exact h trivial | skip
  all_goals
    first
    | (iintro _; itrivial)
    | (simpa only [mem_cast, Option.getD_some] using (show P v ⊢ P v from .rfl))
    | (iintro _; ipureintro; intro st; simp only [mem_cast, Option.getD_some])

theorem mem_cast_compat_int (P : val → IProp GF) (v : val) (ot : op_type)
    (st : gset addr × heap_state) (mt : MemcastCompat) (it : int_type)
    (hot : is_int_ot ot it) (h : P v ⊢ ⌜∃ n, val_to_Z v it = some n⌝) :
    P v ⊢ match mt with
      | .MCNone => True
      | .MCCopy => P (mem_cast v ot st)
      | .MCId => ⌜mem_cast_id v ot⌝ := by
  apply mem_cast_compat_id
  iintro H
  ihave %hv := h $$ H
  obtain ⟨n, hn⟩ := hv
  exact pure_intro (int_memcast_id it n ot v hot hn)

theorem mem_cast_compat_loc (P : val → IProp GF) (v : val) (ot : op_type)
    (st : gset addr × heap_state) (mt : MemcastCompat)
    (hot : is_ptr_ot ot) (h : P v ⊢ ⌜∃ l, v = val_of_loc l⌝) :
    P v ⊢ match mt with
      | .MCNone => True
      | .MCCopy => P (mem_cast v ot st)
      | .MCId => ⌜mem_cast_id v ot⌝ := by
  apply mem_cast_compat_id
  iintro H
  ihave %hv := h $$ H
  obtain ⟨l, rfl⟩ := hv
  ipureintro
  cases ot <;> simp only [is_ptr_ot] at hot
  all_goals try contradiction
  · exact mem_cast_id_loc l
  · intro st
    simp only [mem_cast, Option.getD_some]

end RefinedC.Typing
