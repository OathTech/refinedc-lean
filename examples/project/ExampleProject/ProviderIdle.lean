import ExampleProject.src.provider_context.generated_proof_idle

/-! A handwritten module of the project, imported by hand from the root module. `src/provider_context.c` imports the
libxml2 buffer model for its first function; this checks that the theorem of its second, unrelated function asks its
caller for nothing but the type system. -/

namespace ExampleProject.ProviderIdle
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing Iris Iris.BI
open ExampleProject.src.provider_context

example {GF : BundledGFunctors} [TypeG GF] :
    ⊢ typed_function (GF := GF) generated_code.impl_idle generated_spec.type_of_idle :=
  generated_proof_idle.type_idle

end ExampleProject.ProviderIdle
