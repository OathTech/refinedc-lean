import RefinedC.Typing.TypeBase

/-!
FOLLOWED: RefinedC 2e89846b, typing/malloc.v (BSD).
The source abstract malloc-resource class and complete malloced type record.
No implementation of malloc_block is assumed or supplied beyond that class.
The early flag is retained although source semantics use it only for proof
search. FindInContext is the same existential logical judgment.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
class MallocG (GF : BundledGFunctors) where
  malloc_block : loc → Int → IProp GF
variable {GF : BundledGFunctors} [MallocG GF]
def FindMallocBlock (_l : loc) : FindInContextInfo GF := ⟨IProp GF,id⟩
@[li_instance] instance (priority := 1001 - 0) related_to_malloc_block {A : Type} (l : loc) (n : A → Int) :
    RelatedTo (fun y => MallocG.malloc_block (GF := GF) l (n y)) := ⟨FindMallocBlock l⟩
theorem find_in_context_malloc_block (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ n,MallocG.malloc_block l n ∗ T (MallocG.malloc_block l n)) ⊢ find_in_context (FindMallocBlock l) T := by
  unfold find_in_context FindMallocBlock
  dsimp only [id]
  iintro ⟨%n,H,HT⟩; iexists MallocG.malloc_block l n; iframe H HT

theorem subsume_malloc_block {A : Type} (M : LiModal GF) (l : loc) (n1 : Int) (n2 : A → Int) (T : A → IProp GF) :
    iprop(∃ x,⌜n1 = n2 x⌝ ∗ T x) ⊢ subsume (MallocG.malloc_block l n1) M (fun x => MallocG.malloc_block l (n2 x)) T := by
  unfold subsume
  iintro ⟨%x,%he,HT⟩ H
  subst n1
  iapply M.li_modal_intro; iexists x; iframe H HT

variable [TypeG GF]
def malloced_gen (_early : Bool) (n : Int) (ty : RefinedType GF) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own β l := match β with | .Own => iprop(ty.ty_own .Own l ∗ MallocG.malloc_block l n) | .Shr => iprop(True)
  ty_own_val _ := iprop(True)
  ty_share _ _ _ := by iintro _; imodintro; itrivial
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := False.elim h
  ty_size_eq _ _ _ h := False.elim h
  ty_deref _ _ _ h := False.elim h
  ty_ref _ _ _ _ h := False.elim h
  ty_memcast_compat _ _ _ _ h := False.elim h

theorem simplify_hyp_malloced_gen (early : Bool) (l : loc) (ty : RefinedType GF) (n : Int) (M : LiModal GF) (T : IProp GF) :
    iprop(MallocG.malloc_block l n -∗ ty.ty_own .Own l -∗ M.li_modal T) ⊢
      simplify_hyp ((malloced_gen early n ty).ty_own .Own l) M T := by
  unfold simplify_hyp; dsimp only [malloced_gen]
  iintro HT ⟨Hl,HP⟩; iapply HT $$ HP Hl

theorem simplify_goal_malloced_early (l : loc) (ty : RefinedType GF) (n : Int) (M : LiModal GF) (T : IProp GF) :
    iprop(MallocG.malloc_block l n ∗ ty.ty_own .Own l ∗ T) ⊢
      simplify_goal M ((malloced_gen true n ty).ty_own .Own l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [malloced_gen]
  iintro ⟨HP,Hl,HT⟩; iframe HT; iframe Hl HP

theorem simplify_goal_malloced_late (l : loc) (ty : RefinedType GF) (n : Int) (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own .Own l ∗ MallocG.malloc_block l n ∗ T) ⊢
      simplify_goal M ((malloced_gen false n ty).ty_own .Own l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [malloced_gen]
  iintro ⟨Hl,HP,HT⟩; iframe HT; iframe Hl HP
abbrev malloced := @malloced_gen GF _ _ false
abbrev malloced_early := @malloced_gen GF _ _ true

/-! The registrations (malloc.v:24–68), `[instance …]` ↦ `def … := [instance …]` with `attribute [instance (1001 - cost)]`. -/
/-- malloc.v:24–26, `[instance find_in_context_malloc_block with FICSyntactic]` at `| 1`. -/
@[reducible] def find_in_context_malloc_block_inst := [instance find_in_context_malloc_block with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_malloc_block_inst
/-- malloc.v:32–33, `[instance subsume_malloc_block]`; cost 0. -/
@[reducible] def subsume_malloc_block_inst := [instance subsume_malloc_block]
attribute [instance 1001 - 0, li_instance] subsume_malloc_block_inst
/-- malloc.v:52–54, `[instance simplify_hyp_malloced_gen with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_malloced_gen_inst := [instance simplify_hyp_malloced_gen with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_malloced_gen_inst
/-- malloc.v:59–61, `[instance simplify_goal_malloced_early with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_malloced_early_inst := [instance simplify_goal_malloced_early with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_malloced_early_inst
/-- malloc.v:66–68, `[instance simplify_goal_malloced_late with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_malloced_late_inst := [instance simplify_goal_malloced_late with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_malloced_late_inst
end RefinedC.Typing
