import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.linux.pkvm.early_alloc.generated_code
import RefinedCExamples.linux.pkvm.early_alloc.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.linux.pkvm.early_alloc.instances
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.linux.pkvm.early_alloc.generated_code RefinedCExamples.linux.pkvm.early_alloc.generated_spec
open RefinedCExamples.linux.pkvm.early_alloc.instances
namespace RefinedCExamples.linux.pkvm.early_alloc.generated_proof_hyp_early_alloc_page

/- Generated from [linux/pkvm/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_hyp_early_alloc_page
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [hyp_early_alloc_page]. -/
  theorem type_hyp_early_alloc_page (global_hyp_early_alloc_contig : loc)  :
    ⊢ global_hyp_early_alloc_contig ◁ᵥ global_hyp_early_alloc_contig @@ function_ptr type_of_hyp_early_alloc_contig -∗
    typed_function (GF := GF) (impl_hyp_early_alloc_page global_hyp_early_alloc_contig) (type_of_hyp_early_alloc_page ) := by
    start_function "hyp_early_alloc_page" ([[base given] remaining]) => arg_arg
    prepare_parameters (base given remaining)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "hyp_early_alloc_page" ["#0"]
end proof_hyp_early_alloc_page
end RefinedCExamples.linux.pkvm.early_alloc.generated_proof_hyp_early_alloc_page
