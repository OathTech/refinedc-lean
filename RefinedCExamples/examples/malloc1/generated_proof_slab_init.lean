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
namespace RefinedCExamples.examples.malloc1.generated_proof_slab_init

/- Generated from [examples/malloc1.c]. -/
section proof_slab_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [slab_init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_slab_init  :
    ⊢ typed_function (GF := GF) impl_slab_init (type_of_slab_init ) := by
    start_function "slab_init" ([[[p chunk_p] n] entry_size]) => arg_s arg_p arg_chunksize arg_entry_size
    prepare_parameters (p chunk_p n entry_size)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "slab_init" ["#0"]
end proof_slab_init
end RefinedCExamples.examples.malloc1.generated_proof_slab_init
