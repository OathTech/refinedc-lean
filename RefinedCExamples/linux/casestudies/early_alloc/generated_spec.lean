import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.linux.casestudies.early_alloc.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.linux.casestudies.early_alloc.generated_code
namespace RefinedCExamples.linux.casestudies.early_alloc.generated_spec

/- Generated from [linux/casestudies/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def PAGE_SIZE : Nat := 4096
  def PAGE_LAYOUT : layout := ly_with_align PAGE_SIZE PAGE_SIZE

  /- Function [hyp_early_alloc_nr_pages] has been skipped. -/

  /- Specifications for function [clear_page]. -/
  def type_of_clear_page : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (PAGE_LAYOUT)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (zeroed (PAGE_LAYOUT)))

  /- Function [hyp_early_alloc_page] has been skipped. -/

  /- Function [hyp_early_alloc_init] has been skipped. -/

  /- Specifications for function [hyp_early_alloc_page1]. -/
  def type_of_hyp_early_alloc_page1 : Nat → FnParams GF :=
    fn(∀ n : Nat; (uninit (void*)); (global_with_type "cur1" OwnState.Own (ty_of_rty (&own (uninit (ly_set_size PAGE_LAYOUT n))))) ∗ (global_with_type "size1" OwnState.Own (n @@ (int (u64)))))
      → ∃ m : Nat, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (zeroed (PAGE_LAYOUT)))
      ) (null))); (global_with_type "size1" OwnState.Own (m @@ (int (u64)))) ∗ (global_with_type "cur1" OwnState.Own (ty_of_rty (&own (uninit (ly_set_size PAGE_LAYOUT m)))))

  /- Specifications for function [hyp_early_alloc_init1]. -/
  def type_of_hyp_early_alloc_init1 : Nat → FnParams GF :=
    fn(∀ n : Nat; (ty_of_rty (&own (uninit (ly_set_size PAGE_LAYOUT n)))), (n @@ (int (u64))); (global_with_type "cur1" OwnState.Own (uninit (void*))) ∗ (global_with_type "size1" OwnState.Own (uninit (u64))) ∗ (global_with_type "base1" OwnState.Own (uninit (void*))))
      → ∃ m : Nat, (void); (global_with_type "size1" OwnState.Own (m @@ (int (u64)))) ∗ (global_with_type "cur1" OwnState.Own (ty_of_rty (&own (uninit (ly_set_size PAGE_LAYOUT m))))) ∗ (global_with_type "base1" OwnState.Own (uninit (void*)))
end spec
end RefinedCExamples.linux.casestudies.early_alloc.generated_spec
