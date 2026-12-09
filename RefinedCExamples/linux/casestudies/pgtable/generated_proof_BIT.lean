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
namespace RefinedCExamples.linux.casestudies.pgtable.generated_proof_BIT

/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_BIT
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [BIT]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_BIT  :
    ⊢ typed_function (GF := GF) impl_BIT (type_of_BIT ) := by
    start_function "BIT" (i) => arg_i
    prepare_parameters (i)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "BIT" ["#0"] [
      (liAllGoals (have := Z_shiftl_1_range i 64; liTry solve_goal)),
      bf_mask_bit,
    ]
end proof_BIT
end RefinedCExamples.linux.casestudies.pgtable.generated_proof_BIT
