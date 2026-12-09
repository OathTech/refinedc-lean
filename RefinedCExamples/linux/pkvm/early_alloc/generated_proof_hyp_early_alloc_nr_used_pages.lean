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
namespace RefinedCExamples.linux.pkvm.early_alloc.generated_proof_hyp_early_alloc_nr_used_pages

/- Generated from [linux/pkvm/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_hyp_early_alloc_nr_used_pages
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [hyp_early_alloc_nr_used_pages]. -/
  theorem type_hyp_early_alloc_nr_used_pages (global_mem : loc)  :
    GlobalG.global_locs (GF := GF) !! "mem" = some global_mem →
    ⊢ typed_function (GF := GF) (impl_hyp_early_alloc_nr_used_pages global_mem) (type_of_hyp_early_alloc_nr_used_pages ) := by
    start_function "hyp_early_alloc_nr_used_pages" ([[base given] remaining])
    prepare_parameters (base given remaining)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "hyp_early_alloc_nr_used_pages" ["#0"] [
      (liAllGoals (liRw [show ∀ a b : Int, a + b - a = b by intros; liOmega]; (liTry solve_goal))),
      (liAllGoals (liRw [Z.shiftr_eq_div_pow _ _ (by decide)]; (liTry done); (liTry liSimp [Z.div]))),
    ]
end proof_hyp_early_alloc_nr_used_pages
end RefinedCExamples.linux.pkvm.early_alloc.generated_proof_hyp_early_alloc_nr_used_pages
