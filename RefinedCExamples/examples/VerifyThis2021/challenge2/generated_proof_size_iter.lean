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
namespace RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_size_iter

/- Generated from [examples/VerifyThis2021/challenge2.c]. -/
section proof_size_iter
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [size_iter]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_size_iter  :
    ⊢ typed_function (GF := GF) impl_size_iter (type_of_size_iter ) := by
    start_function "size_iter" ([v l]) => arg_head local_len
    prepare_parameters (v l)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ v2 : val,
        ∃ l1 : List Int,
        arg_head ◁ₗ (own_constrained (nonshr_constraint (v2 ◁ᵥ l1 @@ list_t)) (value (PtrOp) (v2))) ∗
        local_len ◁ₗ ((l.length - l1.length) @@ (int (size_t))) ∗
        (v ◁ᵥ (wand_val (void*) (v2 ◁ᵥ l1 @@ list_t) (l @@ (list_t))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "size_iter" ["#0", "#1"]
end proof_size_iter
end RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_size_iter
