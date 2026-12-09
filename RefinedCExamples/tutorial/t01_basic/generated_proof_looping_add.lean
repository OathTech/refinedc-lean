import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t01_basic.generated_code
import RefinedCExamples.tutorial.t01_basic.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t01_basic.generated_code RefinedCExamples.tutorial.t01_basic.generated_spec
namespace RefinedCExamples.tutorial.t01_basic.generated_proof_looping_add

/- Generated from [tutorial/t01_basic.c]. -/
section proof_looping_add
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [looping_add]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_looping_add  :
    ⊢ typed_function (GF := GF) impl_looping_add (type_of_looping_add ) := by
    start_function "looping_add" ([va vb]) => arg_a arg_b
    prepare_parameters (va vb)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ acc : Int,
        arg_a ◁ₗ (acc @@ (int (i32))) ∗
        arg_b ◁ₗ ((va + vb - acc) @@ (int (i32))) ∗
        ⌜0 <= acc⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "looping_add" ["#0", "#1"]
end proof_looping_add
end RefinedCExamples.tutorial.t01_basic.generated_proof_looping_add
