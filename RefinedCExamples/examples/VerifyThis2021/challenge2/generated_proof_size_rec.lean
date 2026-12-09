import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code
import RefinedCExamples.examples.VerifyThis2021.challenge2.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.VerifyThis2021.challenge2.defs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code RefinedCExamples.examples.VerifyThis2021.challenge2.generated_spec
open RefinedCExamples.examples.VerifyThis2021.challenge2.defs
namespace RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_size_rec

/- Generated from [examples/VerifyThis2021/challenge2.c]. -/
section proof_size_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [size_rec]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_size_rec (global_size_rec : loc)  :
    ⊢ global_size_rec ◁ᵥ global_size_rec @@ function_ptr type_of_size_rec -∗
    typed_function (GF := GF) (impl_size_rec global_size_rec) (type_of_size_rec ) := by
    start_function "size_rec" ([v l]) => arg_head
    prepare_parameters (v l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "size_rec" ["#0"]
end proof_size_rec
end RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_size_rec
