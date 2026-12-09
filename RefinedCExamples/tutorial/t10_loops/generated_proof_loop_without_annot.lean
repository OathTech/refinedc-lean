import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t10_loops.generated_code
import RefinedCExamples.tutorial.t10_loops.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t10_loops.generated_code RefinedCExamples.tutorial.t10_loops.generated_spec
namespace RefinedCExamples.tutorial.t10_loops.generated_proof_loop_without_annot

/- Generated from [tutorial/t10_loops.c]. -/
section proof_loop_without_annot
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [loop_without_annot]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_loop_without_annot  :
    ⊢ typed_function (GF := GF) impl_loop_without_annot (type_of_loop_without_annot ) := by
    start_function "loop_without_annot" ([]) => arg_a arg_b arg_c local_z
    split_blocks ((
      <[ "#7" := iprop(
        arg_a ◁ₗ (ty_of_rty (int (i32))) ∗
        arg_b ◁ₗ (ty_of_rty (int (i32))) ∗
        arg_c ◁ₗ (ty_of_rty (int (i32))) ∗
        local_z ◁ₗ uninit (it_layout i32)
    )]> (
      <[ "#1" := iprop(
        arg_a ◁ₗ (ty_of_rty (int (i32))) ∗
        arg_b ◁ₗ (ty_of_rty (int (i32))) ∗
        arg_c ◁ₗ (ty_of_rty (int (i32))) ∗
        local_z ◁ₗ uninit (it_layout i32)
    )]> 
      ∅)
    ) : gmap label (IProp GF)) (
      IPROP_HINT (GF := GF) (BLOCK_PRECOND "#4") (fun _ : Unit => iprop(True
        )) ::
      ([] : List Prop)
    )
    generated_proof_script "loop_without_annot" ["#0", "#7", "#1"]
end proof_loop_without_annot
end RefinedCExamples.tutorial.t10_loops.generated_proof_loop_without_annot
