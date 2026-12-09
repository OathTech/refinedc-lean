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
namespace RefinedCExamples.linux.pkvm.early_alloc.generated_proof_hyp_early_alloc_contig

/- Generated from [linux/pkvm/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_hyp_early_alloc_contig
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [hyp_early_alloc_contig]. -/
  theorem type_hyp_early_alloc_contig (global_mem global_copy_alloc_id global_memset : loc)  :
    GlobalG.global_locs (GF := GF) !! "mem" = some global_mem →
    ⊢ global_copy_alloc_id ◁ᵥ global_copy_alloc_id @@ inline_function_ptr impl_copy_alloc_id -∗
    global_memset ◁ᵥ global_memset @@ function_ptr type_of_memset -∗
    typed_function (GF := GF) (impl_hyp_early_alloc_contig global_mem global_copy_alloc_id global_memset) (type_of_hyp_early_alloc_contig ) := by
    start_function "hyp_early_alloc_contig" ([[[base given] remaining] n]) => arg_nr_pages local_size local_ret
    prepare_parameters (base given remaining n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "hyp_early_alloc_contig" ["#0"] [
      (liAllGoals ((liTry liRw [Z.shiftl_eq_mul_pow _ _ (by decide)] at *) <;> (liTry liOmega))),
      (liAllGoals ((liTry liRw [ly_offset_PAGES]) <;> (liTry solve_goal))),
    ]
end proof_hyp_early_alloc_contig
end RefinedCExamples.linux.pkvm.early_alloc.generated_proof_hyp_early_alloc_contig
