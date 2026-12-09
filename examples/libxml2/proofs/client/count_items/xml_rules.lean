import RefinedC.Typing
import proofs.client.count_items.xml_contract
/-!
Typing rules for the types of `xml_contract.lean`, proved from their definitions. They add no assumption: they tell
the automation how to use the contract's types, as `spinlock_def` does for its lock type.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
namespace proofs.client.count_items.xml_rules
open proofs.client.count_items.xml_contract

section rules
variable {GF : BundledGFunctors} [TypeG GF]

/-- Passing a node handle where a handle is expected: the two documents and the two nodes must be the same. The
library's generic rule compares the two handle types as a whole and cannot determine the callee's document from the
argument, because the document is named inside the handle type. -/
theorem xmlNodeHandle_subsume {A : Type} (M : LiModal GF) (d1 : loc) (o1 : Option loc) (d2 : A → loc)
    (o2 : A → Option loc) (v : val) (T : A → IProp GF) :
    iprop(∃ x, ⌜d1 = d2 x⌝ ∗ ⌜o1 = o2 x⌝ ∗ T x) ⊢
      subsume ((o1 @@ optionalO (fun a => a @@ &shr (xmlNodeTok d1)) null).ty_own_val v) M
        (fun x => ((o2 x) @@ optionalO (fun a => a @@ &shr (xmlNodeTok (d2 x))) null).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%x, %hd, %ho, HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  rw [hd, ho]; iexact H
@[reducible] def xmlNodeHandle_subsume_inst := [instance xmlNodeHandle_subsume]
attribute [instance 1001 - 0, li_instance] xmlNodeHandle_subsume_inst
end rules

end proofs.client.count_items.xml_rules
