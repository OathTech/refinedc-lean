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
namespace RefinedCExamples.linux.casestudies.pgtable.generated_proof_GENMASK

/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_GENMASK
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [GENMASK]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_GENMASK  :
    ⊢ typed_function (GF := GF) impl_GENMASK (type_of_GENMASK ) := by
    start_function "GENMASK" ([h l]) => arg_h arg_l
    prepare_parameters (h l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "GENMASK" ["#0"] [
      (liAllGoals (have ⟨_, _⟩ : 1 ≤ 1 ≪ l ∧ 1 ≪ l ≤ Z.pow 2 64 - 1 := by apply Z_shiftl_1_range; solve_goal)),
      (liAllGoals (liTry ((have hmax : max_int u64 = Z.pow 2 64 - 1 := by solve_goal); liRw [hmax]))),
      (liAllGoals (liTry ((have hly : (it_layout i64).ly_size * 8 = bits_per_int u64 := by solve_goal); liRw [hly]))),
      (liAllGoals (liTry ((have hbits : bits_per_int u64 = 64 := by solve_goal); liRw [hbits]))),
      (liAllGoals (liTry ((have hlunot : Z_lunot 64 0 = Z.pow 2 64 - 1 := by solve_goal); liRw [hlunot]))),
      (liAllGoals (liTry solve_goal)),
      bf_mask_gen,
    ]
end proof_GENMASK
end RefinedCExamples.linux.casestudies.pgtable.generated_proof_GENMASK
