import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
import RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.linux.casestudies.page_alloc_find_buddy.page_alloc_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_spec
open RefinedCExamples.linux.casestudies.page_alloc_find_buddy.page_alloc_def
namespace RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_proof___find_buddy

/- Generated from [linux/casestudies/page_alloc_find_buddy.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof___find_buddy
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [__find_buddy]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  theorem type___find_buddy (global___hyp_vmemmap : loc)  :
    GlobalG.global_locs (GF := GF) !! "__hyp_vmemmap" = some global___hyp_vmemmap →
    (GlobalG.global_initialized_types (GF := GF))["__hyp_vmemmap"]? = some (GlobalType.mk (loc) (fun vmemmap => ((vmemmap @@ (intptr (u64))) : RefinedType GF))) →
    ⊢ typed_function (GF := GF) (impl___find_buddy global___hyp_vmemmap) (type_of___find_buddy ) := by
    start_function "__find_buddy" ([[[[[[[[pool pageloc] page] vmemmap] pages] npages] range_start_idx] order] max_order]) => arg_pool arg_p arg_order local_addr
    prepare_parameters (pool pageloc page vmemmap pages npages range_start_idx order max_order)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "__find_buddy" ["#0"] [
      (liAllGoals (try (unfold find_buddy PAGE_SHIFT PAGE_SIZE at *))),
      (liAllGoals (try (liRefine Int.le_trans ?_ ‹_›; liRw [Z.shiftl_eq_mul_pow _ _ (by liLia)]; liLia))),
      (liAllGoals (try (liRw [Z.shiftl_eq_mul_pow _ _ (by liLia)]; liRefine Int.le_trans (Int.mul_le_mul_of_nonneg_left (Z.pow_two_le_pow_two (by liLia) (by liLia)) (by liLia)) ?_))),
      (liAllGoals (try (intro h; have h := (find_buddy_result_eq _ _ _ _ (by solve_goal)).mp h; solve_goal))),
      (liAllGoals (try (apply (find_buddy_result' page range_start_idx order npages) <;> solve_goal))),
      (liAllGoals (try (apply (find_buddy_result_eq _ _ _ _ (by solve_goal)).mpr <;> solve_goal))),
      (liAllGoals (try (apply (find_buddy_result_eq _ _ _ _ (by solve_goal)).mp <;> solve_goal))),
    ]
end proof___find_buddy
end RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_proof___find_buddy
