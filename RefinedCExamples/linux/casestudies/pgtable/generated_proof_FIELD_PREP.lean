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
namespace RefinedCExamples.linux.casestudies.pgtable.generated_proof_FIELD_PREP

/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_FIELD_PREP
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [FIELD_PREP]. -/
  open RefinedC.Typing.BuiltinsSpecs (type_of___builtin_ffsll)
  rc_omit_unused [GlobalG GF] in
  theorem type_FIELD_PREP (global___builtin_ffsll : loc)  :
    ⊢ global___builtin_ffsll ◁ᵥ global___builtin_ffsll @@ function_ptr type_of___builtin_ffsll -∗
    typed_function (GF := GF) (impl_FIELD_PREP global___builtin_ffsll) (type_of_FIELD_PREP ) := by
    start_function "FIELD_PREP" ([[a k] v]) => arg__mask arg__val
    prepare_parameters (a k v)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "FIELD_PREP" ["#0"] [
      (liAllGoals (have ⟨_, _⟩ : v ≤ v ≪ a ∧ v ≪ a ≤ Z.pow 2 64 - 1 := by apply (Z_shl_bound k _ _ _) <;> solve_goal)),
      (liAllGoals (liTry ((have hmax : max_int u64 = Z.pow 2 64 - 1 := by solve_goal); liRw [hmax]))),
      (liAllGoals (liTry (liRw [Int.add_sub_cancel, Z_least_significant_one_nonempty_mask] <;> liTry (liRw [bf_slice_shl])))),
      (liAllGoals (liTry solve_goal)),
    ]
end proof_FIELD_PREP
end RefinedCExamples.linux.casestudies.pgtable.generated_proof_FIELD_PREP
