import RefinedC.Typing.TypeBase
import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.ProgramJudgements
/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:607–617,647–816 (BSD).
Context descriptors keep the source existential resource judgment, with explicit
carrier types. No search interpreter is supplied. The resource laws retain
generic modalities and the ownership/bounds/liveness premises; CanSolve and
CheckOwnInContext are expanded to their logical contents.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors}
variable [TypeG GF]
def FindLoc (l : loc) : FindInContextInfo GF := ⟨OwnState × RefinedType GF,fun (β,ty) => ty.ty_own β l⟩
def FindVal (v : val) : FindInContextInfo GF := ⟨RefinedType GF,fun ty => ty.ty_own_val v⟩
def FindValP (_v : val) : FindInContextInfo GF := ⟨IProp GF,id⟩
def FindValOrLoc (_v : val) (_l : loc) : FindInContextInfo GF := ⟨IProp GF,id⟩
def FindLocInBounds (_l : loc) : FindInContextInfo GF := ⟨IProp GF,id⟩
def FindAllocAlive (_l : loc) : FindInContextInfo GF := ⟨IProp GF,id⟩
theorem find_in_context_type_loc_id (l : loc) (T : OwnState × RefinedType GF → IProp GF) :
    iprop(∃ (β : OwnState) (ty : RefinedType GF),ty.ty_own β l ∗ T (β,ty)) ⊢ find_in_context (FindLoc l) T := by
  unfold find_in_context FindLoc
  iintro ⟨%β,%ty,H,HT⟩; iexists (β,ty); iframe

theorem find_in_context_type_val_id (v : val) (T : RefinedType GF → IProp GF) :
    iprop(∃ ty : RefinedType GF,ty.ty_own_val v ∗ T ty) ⊢ find_in_context (FindVal v) T := .rfl
theorem find_in_context_type_val_P_id (v : val) (T : IProp GF → IProp GF) :
    iprop(∃ ty : RefinedType GF,ty.ty_own_val v ∗ T (ty.ty_own_val v)) ⊢ find_in_context (FindValP v) T := by
  dsimp only [find_in_context,FindValP,id]
  iintro ⟨%ty,H,HT⟩
  iexists (ty.ty_own_val v); iframe
theorem find_in_context_type_val_P_loc_id (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ (β : OwnState) (ty : RefinedType GF),ty.ty_own β l ∗ T (ty.ty_own β l)) ⊢ find_in_context (FindValP (val_of_loc l)) T := by
  dsimp only [find_in_context,FindValP,id]
  iintro ⟨%β,%ty,H,HT⟩
  iexists (ty.ty_own β l); iframe
theorem find_in_context_type_val_or_loc_P_id_val (v : val) (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ ty : RefinedType GF,ty.ty_own_val v ∗ T (ty.ty_own_val v)) ⊢ find_in_context (FindValOrLoc v l) T := by
  dsimp only [find_in_context,FindValOrLoc,id]
  iintro ⟨%ty,H,HT⟩
  iexists (ty.ty_own_val v); iframe
theorem find_in_context_type_val_or_loc_P_val_loc (lv l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ (β : OwnState) (ty : RefinedType GF),ty.ty_own β lv ∗ T (ty.ty_own β lv)) ⊢ find_in_context (FindValOrLoc (val_of_loc lv) l) T := by
  dsimp only [find_in_context,FindValOrLoc,id]
  iintro ⟨%β,%ty,H,HT⟩
  iexists (ty.ty_own β lv); iframe
theorem find_in_context_type_val_or_loc_P_id_loc (v : val) (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ (β : OwnState) (ty : RefinedType GF),ty.ty_own β l ∗ T (ty.ty_own β l)) ⊢ find_in_context (FindValOrLoc v l) T := by
  dsimp only [find_in_context,FindValOrLoc,id]
  iintro ⟨%β,%ty,H,HT⟩
  iexists (ty.ty_own β l); iframe
theorem find_in_context_loc_in_bounds (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ n,loc_in_bounds l n ∗ T (loc_in_bounds l n)) ⊢ find_in_context (FindLocInBounds l) T := by
  dsimp only [find_in_context,FindLocInBounds,id]
  iintro ⟨%n,H,HT⟩
  iexists (loc_in_bounds l n); iframe
theorem find_in_context_loc_in_bounds_loc (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ (β : OwnState) (ty : RefinedType GF),ty.ty_own β l ∗ T (ty.ty_own β l)) ⊢ find_in_context (FindLocInBounds l) T := by
  dsimp only [find_in_context,FindLocInBounds,id]
  iintro ⟨%β,%ty,H,HT⟩
  iexists (ty.ty_own β l); iframe
theorem find_in_context_alloc_alive_loc (l : loc) (T : IProp GF → IProp GF) :
    iprop(∃ (β : OwnState) (ty : RefinedType GF),ty.ty_own β l ∗ T (ty.ty_own β l)) ⊢ find_in_context (FindAllocAlive l) T := by
  dsimp only [find_in_context,FindAllocAlive,id]
  iintro ⟨%β,%ty,H,HT⟩
  iexists (ty.ty_own β l); iframe
theorem find_in_context_alloc_alive_global (l : loc) (T : IProp GF → IProp GF) :
    iprop(alloc_global l ∗ T (alloc_global l)) ⊢ find_in_context (FindAllocAlive l) T := by
  dsimp only [find_in_context,FindAllocAlive,id]
  iintro ⟨H,HT⟩; iexists (alloc_global l); iframe
theorem subsume_loc_in_bounds {A : Type} (M : LiModal GF) (ty : RefinedType GF) (β : OwnState) (l : loc)
    (n m : Nat) [LocInBounds ty β m] (T : A → IProp GF) :
    iprop(ty.ty_own β l -∗ M.li_modal (iprop(⌜n ≤ m⌝ ∗ ∃ x,T x))) ⊢
      subsume (ty.ty_own β l) M (fun _ : A => loc_in_bounds l n) T := by
  unfold subsume
  iintro HT H
  ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := ty) (β := β) (n := m) l $$ H
  ihave HM := HT $$ H
  iapply M.li_modal_bind
  iframe HM
  iintro ⟨%hn,%x,HT⟩
  iapply M.li_modal_intro
  iexists x; iframe HT
  iapply loc_in_bounds_shorten l m n hn $$ Hb

theorem subsume_loc_in_bounds_evar {A : Type} (M : LiModal GF) (ty : RefinedType GF) (β : OwnState) (l : loc)
    (n : A → Nat) (m : Nat) [LocInBounds ty β m] (T : A → IProp GF) :
    iprop(ty.ty_own β l -∗ M.li_modal (iprop(∃ x,⌜n x = m⌝ ∗ T x))) ⊢
      subsume (ty.ty_own β l) M (fun x => loc_in_bounds l (n x)) T := by
  unfold subsume
  iintro HT H
  ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := ty) (β := β) (n := m) l $$ H
  ihave HM := HT $$ H
  iapply M.li_modal_bind
  iframe HM
  iintro ⟨%x,%hn,HT⟩
  iapply M.li_modal_intro
  iexists x; dsimp only; rw [hn]; iframe HT Hb

theorem subsume_alloc_alive_global {A : Type} (M : LiModal GF) (l : loc) (T : A → IProp GF) :
    iprop(∃ x,T x) ⊢ subsume (alloc_global l) M (fun _ : A => alloc_alive_loc l) T := by
  unfold subsume
  iintro ⟨%x,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply alloc_global_alive l $$ H

theorem subsume_alloc_alive {A : Type} (M : LiModal GF) (ty : RefinedType GF) (β : OwnState) (l : loc)
    (P : IProp GF) [AllocAlive ty β P] (T : A → IProp GF) :
    iprop(P ∗ ∃ x,T x) ⊢ subsume (ty.ty_own β l) M (fun _ : A => alloc_alive_loc l) T := by
  unfold subsume
  iintro ⟨HP,%x,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply AllocAlive.alloc_alive_alive l $$ HP H

theorem subsume_alloc_alive_type_alive {A : Type} (M : LiModal GF) (ty : RefinedType GF) (β : OwnState) (l : loc)
    [CheckOwnInContext (type_alive ty β)] (T : A → IProp GF) :
    iprop(type_alive ty β ∗ ∃ x,T x) ⊢ subsume (ty.ty_own β l) M (fun _ : A => alloc_alive_loc l) T := by
  unfold subsume type_alive
  iintro ⟨#Ha,%x,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply Ha $$ %l H

theorem simplify_goal_type_alive (ty : RefinedType GF) (β : OwnState) (P : IProp GF)
    [AllocAlive ty β P] (M : LiModal GF) (T : IProp GF) :
    iprop(□ P ∗ T) ⊢ simplify_goal M (type_alive ty β) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  unfold type_alive
  iintro ⟨#HP,HT⟩; iframe HT
  iintro !> %l H
  iapply AllocAlive.alloc_alive_alive l $$ HP H

theorem subsume_loc_in_bounds_leq {A : Type} (M : LiModal GF) (l : loc) (n1 n2 : Nat) (T : A → IProp GF) :
    iprop(⌜n2 ≤ n1⌝ ∗ ∃ x,T x) ⊢ subsume (loc_in_bounds l n1) M (fun _ : A => loc_in_bounds l n2) T := by
  unfold subsume
  iintro ⟨%hn,%x,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply loc_in_bounds_shorten l n1 n2 hn $$ H

theorem subsume_loc_in_bounds_leq_evar {A : Type} (M : LiModal GF) (l : loc) (n1 : Nat) (n2 : A → Nat) (T : A → IProp GF) :
    iprop(∃ x,⌜n2 x = n1⌝ ∗ T x) ⊢ subsume (loc_in_bounds l n1) M (fun x => loc_in_bounds l (n2 x)) T := by
  unfold subsume
  iintro ⟨%x,%hn,HT⟩ H
  iapply M.li_modal_intro; iexists x; dsimp only; rw [hn]; iframe HT H

/-! programs.v:651–731: the `find_in_context` registrations (`[instance … with FICSyntactic]`) with their priorities;
programs.v:756–815: the subsumption and simplification registrations. -/

@[reducible] def find_in_context_type_loc_id_inst := [instance find_in_context_type_loc_id with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_type_loc_id_inst
@[reducible] def find_in_context_type_val_id_inst := [instance find_in_context_type_val_id with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_type_val_id_inst
@[reducible] def find_in_context_type_val_P_id_inst := [instance find_in_context_type_val_P_id with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_type_val_P_id_inst
@[reducible] def find_in_context_type_val_P_loc_id_inst := [instance find_in_context_type_val_P_loc_id with FICSyntactic]
attribute [instance 1001 - 10, li_instance] find_in_context_type_val_P_loc_id_inst
@[reducible] def find_in_context_type_val_or_loc_P_id_val_inst := [instance find_in_context_type_val_or_loc_P_id_val with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_type_val_or_loc_P_id_val_inst
@[reducible] def find_in_context_type_val_or_loc_P_val_loc_inst := [instance find_in_context_type_val_or_loc_P_val_loc with FICSyntactic]
attribute [instance 1001 - 10, li_instance] find_in_context_type_val_or_loc_P_val_loc_inst
@[reducible] def find_in_context_type_val_or_loc_P_id_loc_inst := [instance find_in_context_type_val_or_loc_P_id_loc with FICSyntactic]
attribute [instance 1001 - 20, li_instance] find_in_context_type_val_or_loc_P_id_loc_inst
@[reducible] def find_in_context_loc_in_bounds_inst := [instance find_in_context_loc_in_bounds with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_loc_in_bounds_inst
@[reducible] def find_in_context_loc_in_bounds_loc_inst := [instance find_in_context_loc_in_bounds_loc with FICSyntactic]
attribute [instance 1001 - 10, li_instance] find_in_context_loc_in_bounds_loc_inst
@[reducible] def find_in_context_alloc_alive_global_inst := [instance find_in_context_alloc_alive_global with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_alloc_alive_global_inst
@[reducible] def find_in_context_alloc_alive_loc_inst := [instance find_in_context_alloc_alive_loc with FICSyntactic]
attribute [instance 1001 - 10, li_instance] find_in_context_alloc_alive_loc_inst

@[li_instance] instance (priority := 1001 - 100) related_to_loc {A : Type} (l : loc) (β : A → OwnState) (ty : A → RefinedType GF) :
    RelatedTo (fun x => (ty x).ty_own (β x) l) := ⟨FindLoc l⟩
@[li_instance] instance (priority := 1001 - 100) related_to_val {A : Type} (v : val) (ty : A → RefinedType GF) :
    RelatedTo (fun x => (ty x).ty_own_val v) := ⟨FindValP v⟩
@[li_instance] instance (priority := 1001 - 100) related_to_loc_in_bounds {A : Type} (l : loc) (n : A → Nat) :
    RelatedTo (fun x => loc_in_bounds (GF := GF) l (n x)) := ⟨FindLocInBounds l⟩
@[li_instance] instance (priority := 1001 - 100) related_to_alloc_alive {A : Type} (l : loc) :
    RelatedTo (fun _ : A => alloc_alive_loc (GF := GF) l) := ⟨FindAllocAlive l⟩

@[li_instance] instance (priority := 1001 - 1000) learnalignment_none (β : OwnState) (ty : RefinedType GF) : LearnAlignment β ty none where
  learnalign_learn _ := by iintro _; ipureintro; trivial

@[reducible] def subsume_loc_in_bounds_inst := [instance subsume_loc_in_bounds]
attribute [instance 1001 - 10, li_instance] subsume_loc_in_bounds_inst
@[reducible] def subsume_loc_in_bounds_evar_inst := [instance subsume_loc_in_bounds_evar]
attribute [instance 1001 - 20, li_instance] subsume_loc_in_bounds_evar_inst
@[reducible] def subsume_alloc_alive_global_inst := [instance subsume_alloc_alive_global]
attribute [instance 1001 - 0, li_instance] subsume_alloc_alive_global_inst
@[reducible] def subsume_alloc_alive_inst := [instance subsume_alloc_alive]
attribute [instance 1001 - 5, li_instance] subsume_alloc_alive_inst
@[reducible] def subsume_alloc_alive_type_alive_inst := [instance subsume_alloc_alive_type_alive]
attribute [instance 1001 - 10, li_instance] subsume_alloc_alive_type_alive_inst
@[reducible] def simplify_goal_type_alive_inst := [instance simplify_goal_type_alive with 0]
attribute [instance 1001 - 2, li_instance] simplify_goal_type_alive_inst
@[reducible] def subsume_loc_in_bounds_leq_inst := [instance subsume_loc_in_bounds_leq]
attribute [instance 1001 - 10, li_instance] subsume_loc_in_bounds_leq_inst
@[reducible] def subsume_loc_in_bounds_leq_evar_inst := [instance subsume_loc_in_bounds_leq_evar]
attribute [instance 1001 - 20, li_instance] subsume_loc_in_bounds_leq_evar_inst

end RefinedC.Typing
