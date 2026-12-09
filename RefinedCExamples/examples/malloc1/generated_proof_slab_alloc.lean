import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.malloc1.generated_code
import RefinedCExamples.examples.malloc1.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.malloc1.generated_code RefinedCExamples.examples.malloc1.generated_spec
namespace RefinedCExamples.examples.malloc1.generated_proof_slab_alloc

/- Generated from [examples/malloc1.c]. -/
section proof_slab_alloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [slab_alloc]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_slab_alloc  :
    ⊢ typed_function (GF := GF) impl_slab_alloc (type_of_slab_alloc ) := by
    start_function "slab_alloc" ([[p n] entry_size]) => arg_s local_r local_f
    prepare_parameters (p n entry_size)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "slab_alloc" ["#0"] [
      (liAllGoals (liTry (liApply has_layout_loc_trans'; solve_goal; liAllGoals done))),
    ]
end proof_slab_alloc
end RefinedCExamples.examples.malloc1.generated_proof_slab_alloc
