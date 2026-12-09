import RefinedC.Typing
import RefinedCExamples.examples.btree.generated_code
import RefinedCExamples.examples.btree.generated_spec
import RefinedCExamples.examples.btree.btree_extra
/-!
The side file the Lean-annotated `examples/btree.c` imports for proofs (`//@rc::import btree_learn from
RefinedCExamples.examples.btree (for proofs only)`): upstream's `examples/proofs/btree/btree_learn.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) in Lean — upstream's own `Learnable` instance:
the learnable data of a B-tree ownership is its invariant, the proof Lean's over the printed
`btree_t_unfold`.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.examples.btree.generated_code RefinedCExamples.examples.btree.generated_spec
open RefinedCExamples.examples.btree.btree_extra
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.btree.btree_learn

section learnable
variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

/-- `btree_learn.v:9`: `Global Program Instance btree_learnabke r l β : Learnable (l ◁ₗ{β} r @ btree_t)` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) btree_learnabke (r : btree_rfmt GF) (l : loc) (β : OwnState) :
    Learnable (l ◁ₗ{β} r @@ btree_t) where
  learnable_data := iprop(⌜∃ n ks vs cs, btree_invariant ORDER r n ks vs cs⌝)
  learnable_learn := by
    rw [(btree_t_unfold r).own β l]
    dsimp only [ty_of_rty, with_refinement_mk, tyexists, tyexists_type]
    rw [ty_exists_rty_eq]
    dsimp only [ty_exists_rty_def, constrained, own_constrained, persistent_own_constraint]
    iintro ⟨%x, _, %hinv⟩
    imodintro
    exact pure_intro ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hinv⟩

end learnable
end RefinedCExamples.examples.btree.btree_learn
