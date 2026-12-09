import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t04_alloc.generated_code
import RefinedCExamples.tutorial.t04_alloc.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t04_alloc.generated_code RefinedCExamples.tutorial.t04_alloc.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.tutorial.t04_alloc.generated_proof_init_talloc

/- Generated from [tutorial/t04_alloc.c]. -/
section proof_init_talloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [init_talloc]. -/
  theorem type_init_talloc (global_allocator_state global_sl_init : loc)  :
    GlobalG.global_locs (GF := GF) !! "allocator_state" = some global_allocator_state →
    (GlobalG.global_initialized_types (GF := GF))["allocator_state"]? = some (GlobalType.mk (Unit) (fun () => ((ty_of_rty (alloc_state)) : RefinedType GF))) →
    ⊢ global_sl_init ◁ᵥ global_sl_init @@ function_ptr type_of_sl_init -∗
    typed_function (GF := GF) (impl_init_talloc global_allocator_state global_sl_init) (type_of_init_talloc ) := by
    start_function "init_talloc" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init_talloc" ["#0"]
end proof_init_talloc
end RefinedCExamples.tutorial.t04_alloc.generated_proof_init_talloc
