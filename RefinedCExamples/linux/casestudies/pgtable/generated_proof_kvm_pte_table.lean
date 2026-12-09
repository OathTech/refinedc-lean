import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.linux.casestudies.pgtable.generated_code
import RefinedCExamples.linux.casestudies.pgtable.generated_spec
import RefinedCExamples.linux.casestudies.pgtable.pgtable_lemmas
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.GroundBounds
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.linux.casestudies.pgtable.generated_code RefinedCExamples.linux.casestudies.pgtable.generated_spec
open RefinedCExamples.linux.casestudies.pgtable.pgtable_lemmas RefinedC.LeanSupport.GroundBounds
namespace RefinedCExamples.linux.casestudies.pgtable.generated_proof_kvm_pte_table

/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_kvm_pte_table
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [kvm_pte_table]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_kvm_pte_table (global_BIT global_FIELD_GET global_kvm_pte_valid : loc)  :
    ⊢ global_BIT ◁ᵥ global_BIT @@ function_ptr type_of_BIT -∗
    global_FIELD_GET ◁ᵥ global_FIELD_GET @@ function_ptr type_of_FIELD_GET -∗
    global_kvm_pte_valid ◁ᵥ global_kvm_pte_valid @@ function_ptr type_of_kvm_pte_valid -∗
    typed_function (GF := GF) (impl_kvm_pte_table global_BIT global_FIELD_GET global_kvm_pte_valid) (type_of_kvm_pte_table ) := by
    start_function "kvm_pte_table" ([pte level]) => arg_pte arg_level
    prepare_parameters (pte level)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "kvm_pte_table" ["#0"]
end proof_kvm_pte_table
end RefinedCExamples.linux.casestudies.pgtable.generated_proof_kvm_pte_table
