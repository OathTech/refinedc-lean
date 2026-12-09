import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t03_list.generated_code
import RefinedCExamples.tutorial.t03_list.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t03_list.generated_code RefinedCExamples.tutorial.t03_list.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.tutorial.t03_list.generated_proof_length_val_rec

/- Generated from [tutorial/t03_list.c]. -/
section proof_length_val_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [length_val_rec]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_length_val_rec (global_length_val_rec : loc)  :
    ⊢ global_length_val_rec ◁ᵥ global_length_val_rec @@ function_ptr type_of_length_val_rec -∗
    typed_function (GF := GF) (impl_length_val_rec global_length_val_rec) (type_of_length_val_rec ) := by
    start_function "length_val_rec" ([v l]) => arg_p
    prepare_parameters (v l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "length_val_rec" ["#0"]
end proof_length_val_rec
end RefinedCExamples.tutorial.t03_list.generated_proof_length_val_rec
