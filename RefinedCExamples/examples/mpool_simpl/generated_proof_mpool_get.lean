import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mpool_simpl.generated_code
import RefinedCExamples.examples.mpool_simpl.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mpool_simpl.generated_code RefinedCExamples.examples.mpool_simpl.generated_spec
namespace RefinedCExamples.examples.mpool_simpl.generated_proof_mpool_get

/- Generated from [examples/mpool_simpl.c]. -/
section proof_mpool_get
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [mpool_get]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_get  :
    ⊢ typed_function (GF := GF) impl_mpool_get (type_of_mpool_get ) := by
    start_function "mpool_get" ([p n]) => arg_p local_entry
    prepare_parameters (p n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_get" ["#0"]
end proof_mpool_get
end RefinedCExamples.examples.mpool_simpl.generated_proof_mpool_get
