import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.quicksort_exercise.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.quicksort_exercise.generated_code
namespace RefinedCExamples.tutorial.quicksort_exercise.generated_spec

/- Generated from [tutorial/quicksort_exercise.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Function [append] has been skipped. -/

  /- Function [partition] has been skipped. -/

  /- Function [quicksort] has been skipped. -/
end spec
end RefinedCExamples.tutorial.quicksort_exercise.generated_spec
