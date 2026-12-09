import RefinedC.Typing.TypeRelations
import RefinedC.Typing.TypeBase
/-!
FOLLOWED: RefinedC 2e89846b, typing/immovable.v (BSD). Complete type record, pointwise Proper laws and the two
simplification rules; the `[instance …]` definitions are instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
def immovable (ty : loc → RefinedType GF) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own β l := (ty l).ty_own β l
  ty_own_val _ := iprop(True)
  ty_share l E h := (ty l).ty_share l E h
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := False.elim h
  ty_size_eq _ _ _ h := False.elim h
  ty_deref _ _ _ h := False.elim h
  ty_ref _ _ _ _ h := False.elim h
  ty_memcast_compat _ _ _ _ h := False.elim h

@[li_proper immovable] theorem immovable_le (ty1 ty2 : loc → RefinedType GF) (h : ∀ l,TypeLe (ty1 l) (ty2 l)) :
    TypeLe (immovable ty1) (immovable ty2) := ⟨fun β l => (h l).own β l,fun _ => .rfl⟩
@[li_proper immovable] theorem immovable_proper (ty1 ty2 : loc → RefinedType GF) (h : ∀ l,TypeEquiv (ty1 l) (ty2 l)) :
    TypeEquiv (immovable ty1) (immovable ty2) := ⟨fun β l => (h l).own β l,fun _ => rfl⟩
theorem simplify_hyp_place_immovable (l : loc) (β : OwnState) (ty : loc → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((ty l).ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp ((immovable ty).ty_own β l) M T := .rfl
/-- immovable.v:24, `[instance simplify_hyp_place_immovable with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_immovable_inst := [instance simplify_hyp_place_immovable with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_immovable_inst
theorem simplify_goal_place_immovable (l : loc) (β : OwnState) (ty : loc → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((ty l).ty_own β l ∗ T) ⊢ simplify_goal M ((immovable ty).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨HP,HT⟩
  iframe HT
  dsimp only [immovable]
  iexact HP
/-- immovable.v:30, `[instance simplify_goal_place_immovable with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_immovable_inst := [instance simplify_goal_place_immovable with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_immovable_inst

end RefinedC.Typing
