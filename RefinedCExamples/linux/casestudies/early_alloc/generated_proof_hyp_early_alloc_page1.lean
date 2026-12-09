import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.linux.casestudies.early_alloc.generated_code
import RefinedCExamples.linux.casestudies.early_alloc.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.linux.casestudies.early_alloc.generated_code RefinedCExamples.linux.casestudies.early_alloc.generated_spec
namespace RefinedCExamples.linux.casestudies.early_alloc.generated_proof_hyp_early_alloc_page1

/- Generated from [linux/casestudies/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_hyp_early_alloc_page1
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [hyp_early_alloc_page1]. -/
  theorem type_hyp_early_alloc_page1 (global_cur1 global_size1 global_clear_page : loc)  :
    GlobalG.global_locs (GF := GF) !! "cur1" = some global_cur1 →
    GlobalG.global_locs (GF := GF) !! "size1" = some global_size1 →
    ⊢ global_clear_page ◁ᵥ global_clear_page @@ function_ptr type_of_clear_page -∗
    typed_function (GF := GF) (impl_hyp_early_alloc_page1 global_cur1 global_size1 global_clear_page) (type_of_hyp_early_alloc_page1 ) := by
    start_function "hyp_early_alloc_page1" (n) => arg_arg local_ret
    prepare_parameters (n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "hyp_early_alloc_page1" ["#0"]
end proof_hyp_early_alloc_page1
end RefinedCExamples.linux.casestudies.early_alloc.generated_proof_hyp_early_alloc_page1
