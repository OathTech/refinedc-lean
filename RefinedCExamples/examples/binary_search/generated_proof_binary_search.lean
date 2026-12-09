import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.binary_search.generated_code
import RefinedCExamples.examples.binary_search.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.binary_search.binary_search_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.binary_search.generated_code RefinedCExamples.examples.binary_search.generated_spec
open RefinedCExamples.examples.binary_search.binary_search_extra
namespace RefinedCExamples.examples.binary_search.generated_proof_binary_search

/- Generated from [examples/binary_search.c]. -/
section proof_binary_search
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [binary_search]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_binary_search  :
    ⊢ typed_function (GF := GF) impl_binary_search (type_of_binary_search ) := by
    start_function "binary_search" ([[[[[R ls] x] p] ty] px]) => arg_comp arg_xs arg_n arg_x local_r local_l local_k
    prepare_parameters (R ls x p ty px)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ vl : Nat,
        ∃ vr : Nat,
        arg_comp ◁ₗ (ty_of_rty (function_ptr (fn(∀ (x, y, px, py) : Int × Int × loc × loc; px @@ &own (ty x), py @@ &own (ty y); True) → ∃ b : Bool, b @@ builtin_boolean; px ◁ₗ ty x ∗ py ◁ₗ ty y ∗ ⌜b = true ↔ R x y⌝))) ∗
        arg_xs ◁ₗ (p @@ (&own (array (void*) (ls.map (fun x => (x.1 @@ &own (ty x.2) : RefinedType GF)))))) ∗
        arg_n ◁ₗ ((ls.length) @@ (int (size_t))) ∗
        arg_x ◁ₗ (px @@ (&own (ty x))) ∗
        local_k ◁ₗ uninit (it_layout size_t) ∗
        local_l ◁ₗ (vl @@ (int (size_t))) ∗
        local_r ◁ₗ (vr @@ (int (size_t))) ∗
        ⌜vl ≤ vr⌝ ∗
        ⌜vr ≤ ls.length⌝ ∗
        ⌜∀ i y, i < vl → (ls.map Prod.snd)[i]? = some y → R y x⌝ ∗
        ⌜∀ i y, vr ≤ i → (ls.map Prod.snd)[i]? = some y → ¬ R y x⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "binary_search" ["#0", "#1"] [
      (liAllGoals (liTry ([revert select (∀ i j, _ → _ → ¬ R _ _); apply; [|apply list_lookup_fmap_Some; eexists (_, _); naive_solver]; solve_goal]; liAllGoals done))),
      (liAllGoals (liTry (liApply binary_search_cond_1; solve_goal; liAllGoals done))),
      (liAllGoals (liTry (liApply binary_search_cond_2; solve_goal; liAllGoals done))),
    ]
end proof_binary_search
end RefinedCExamples.examples.binary_search.generated_proof_binary_search
