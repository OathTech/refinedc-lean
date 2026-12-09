import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mutable_map.generated_code
import RefinedCExamples.examples.mutable_map.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.mutable_map.mutable_map_extra
import RefinedCExamples.examples.mutable_map.mutable_map_addition
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mutable_map.generated_code RefinedCExamples.examples.mutable_map.generated_spec
open RefinedCExamples.examples.mutable_map.mutable_map_extra RefinedCExamples.examples.mutable_map.mutable_map_addition
namespace RefinedCExamples.examples.mutable_map.generated_proof_xmalloc

/- Generated from [examples/mutable_map.c]. -/
section proof_xmalloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [xmalloc]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_xmalloc (global_malloc global_safe_exit : loc)  :
    ⊢ global_malloc ◁ᵥ global_malloc @@ function_ptr type_of_malloc -∗
    global_safe_exit ◁ᵥ global_safe_exit @@ function_ptr type_of_safe_exit -∗
    typed_function (GF := GF) (impl_xmalloc global_malloc global_safe_exit) (type_of_xmalloc ) := by
    start_function "xmalloc" (n) => arg_sz local_p
    prepare_parameters (n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "xmalloc" ["#0"]
end proof_xmalloc
end RefinedCExamples.examples.mutable_map.generated_proof_xmalloc
