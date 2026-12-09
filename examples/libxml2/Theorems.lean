import RefinedC
import proofs.client.count_items.generated_proof_count_items
import proofs.tree.tree_accessors.generated_proof_xmlDocGetRootElement
import proofs.tree.tree_accessors.generated_proof_xmlFirstElementChild
import proofs.tree.tree_accessors.generated_proof_xmlNextElementSibling
/-!
The libxml2 case study's theorem root, and the theorem that joins the client to the proved library bodies.

`count_items` is proved for every instance of the assumed resources `XmlLib` and against assumed contracts for five
library functions. Three of those functions have body proofs for the instance in which document ownership is defined
over the real structs (`xmlLibC`). `count_items_with_proved_accessors` puts the two together: for that instance, the
client needs contracts assumed only for `xmlReadMemory` and `xmlFreeDoc`.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open proofs.client.count_items.xml_contract proofs.tree.tree_accessors.doc_repr

namespace Libxml2Case

section joined
variable {GF : BundledGFunctors} [TypeG GF] [XmlGlobals GF]

omit [XmlGlobals GF] in
/-- An address that holds a function with a proved body is a function pointer of that function's contract. -/
theorem fnptr_of_proved {A : Type} (f : loc) (fn : function) (fp : A → FnParams GF)
    (h : ⊢ typed_function (GF := GF) fn fp) : fntbl_entry f fn ⊢ val_of_loc f ◁ᵥ f @@ function_ptr fp := by
  dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
  iintro H
  iexists fn; iframe H
  isplit; exact pure_intro rfl
  iintro !>
  iapply h

/-- `count_items`, with the three element accessors proved and only `xmlReadMemory` and `xmlFreeDoc` assumed.

The hypotheses: the three accessor addresses hold the functions translated from the real bodies (`fntbl_entry`), and
the other two addresses hold functions meeting the contract. Still assumed besides: the "library ready" resource
(`XmlGlobals`), and inside `xmlReadMemory`'s contract what the parser returns. -/
theorem count_items_with_proved_accessors (gRoot gFirst gFree gNext gRead : loc) :
    ⊢ fntbl_entry gRoot proofs.tree.tree_accessors.generated_code.impl_xmlDocGetRootElement -∗
      fntbl_entry gFirst proofs.tree.tree_accessors.generated_code.impl_xmlFirstElementChild -∗
      fntbl_entry gNext proofs.tree.tree_accessors.generated_code.impl_xmlNextElementSibling -∗
      gFree ◁ᵥ gFree @@ function_ptr proofs.client.count_items.generated_spec.type_of_xmlFreeDoc -∗
      gRead ◁ᵥ gRead @@ function_ptr proofs.client.count_items.generated_spec.type_of_xmlReadMemory -∗
      typed_function (GF := GF) (proofs.client.count_items.generated_code.impl_count_items gRoot gFirst gFree gNext gRead)
        proofs.client.count_items.generated_spec.type_of_count_items := by
  iintro Hroot Hfirst Hnext Hfree Hread
  iapply proofs.client.count_items.generated_proof_count_items.type_count_items gRoot gFirst gFree gNext gRead
    $$ [Hroot] [Hfirst] Hfree [Hnext] Hread
  · -- the client's copy of the contract and the library unit's copy are the same term
    have h : ⊢ typed_function (GF := GF) proofs.tree.tree_accessors.generated_code.impl_xmlDocGetRootElement
        proofs.client.count_items.generated_spec.type_of_xmlDocGetRootElement :=
      proofs.tree.tree_accessors.generated_proof_xmlDocGetRootElement.type_xmlDocGetRootElement
    iapply fnptr_of_proved gRoot _ _ h $$ Hroot
  · -- the client's copy of the contract and the library unit's copy are the same term
    have h : ⊢ typed_function (GF := GF) proofs.tree.tree_accessors.generated_code.impl_xmlFirstElementChild
        proofs.client.count_items.generated_spec.type_of_xmlFirstElementChild :=
      proofs.tree.tree_accessors.generated_proof_xmlFirstElementChild.type_xmlFirstElementChild
    iapply fnptr_of_proved gFirst _ _ h $$ Hfirst
  · -- the client's copy of the contract and the library unit's copy are the same term
    have h : ⊢ typed_function (GF := GF) proofs.tree.tree_accessors.generated_code.impl_xmlNextElementSibling
        proofs.client.count_items.generated_spec.type_of_xmlNextElementSibling :=
      proofs.tree.tree_accessors.generated_proof_xmlNextElementSibling.type_xmlNextElementSibling
    iapply fnptr_of_proved gNext _ _ h $$ Hnext
end joined

end Libxml2Case
