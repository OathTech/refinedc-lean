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
namespace RefinedCExamples.linux.casestudies.pgtable.generated_proof_hyp_map_set_prot_attr

/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_hyp_map_set_prot_attr
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [hyp_map_set_prot_attr]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_hyp_map_set_prot_attr (global_BIT global_FIELD_PREP global_GENMASK : loc)  :
    ⊢ global_BIT ◁ᵥ global_BIT @@ function_ptr type_of_BIT -∗
    global_FIELD_PREP ◁ᵥ global_FIELD_PREP @@ function_ptr type_of_FIELD_PREP -∗
    global_GENMASK ◁ᵥ global_GENMASK @@ function_ptr type_of_GENMASK -∗
    typed_function (GF := GF) (impl_hyp_map_set_prot_attr global_BIT global_FIELD_PREP global_GENMASK) (type_of_hyp_map_set_prot_attr ) := by
    start_function "hyp_map_set_prot_attr" ([[[[[[[[[[prot phys] a] attr] mtype] ap] xn] err] mm_ops] o] d]) => arg_prot arg_data local_mtype local_sh local_ap local_attr local_device
    prepare_parameters (prot phys a attr mtype ap xn err mm_ops o d)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "hyp_map_set_prot_attr" ["#0"]
end proof_hyp_map_set_prot_attr
end RefinedCExamples.linux.casestudies.pgtable.generated_proof_hyp_map_set_prot_attr
