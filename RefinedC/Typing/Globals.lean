import RefinedC.Typing.TypeBase
import RefinedC.Typing.Axioms
/-!
FOLLOWED: RefinedC 2e89846b, typing/globals.v (BSD). The two records, the global and initialized predicates, their
rules with upstream's `TCFastDone` class premises, the registrations through `i2p` at upstream's costs.
`global_initialized_types` is spelled `Std.ExtTreeMap String (GlobalType GF)` with `[name]?` where upstream writes
`gmap string global_type` and `!!`: `GlobalType` inhabits `Type 1` and the port's `gmap`/`!!` counterparts are `Type`-valued
(the Caesium backlog's row; the rows open on it). Upstream's `rew [λ x, x] Heq in x` is `cast Heq x`.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors}
variable [TypeG GF]
/-- globals.v:7: `Record global_type`. The type of an initialised global: a refinement type family and its index
type. -/
structure GlobalType (GF : BundledGFunctors) [TypeG GF] where
  gt_A : Type
  gt_type : gt_A → RefinedType GF
/-- globals.v:13: `Class globalG`. The program's global variables: the location of each by name (`global_locs`) and
the type of each initialised one (`global_initialized_types`). `global_with_type` and `initialized` read it, so a
specification that mentions a global needs `[GlobalG GF]`; generated modules declare it throughout, and the adequacy
theorems supply the instance. -/
class GlobalG (GF : BundledGFunctors) [TypeG GF] where
  global_locs : gmap String loc
  global_initialized_types : Std.ExtTreeMap String (GlobalType GF)
variable [GlobalG GF]

def global_with_type (name : String) (β : OwnState) (ty : RefinedType GF) : IProp GF :=
  iprop(∃ l,⌜GlobalG.global_locs (GF := GF) !! name = some l⌝ ∗ ty.ty_own β l)
def initialized_raw {A : Type} (_name : String) (x : A) (l' : Option loc) (ty' : Option (GlobalType GF)) : IProp GF :=
  iprop(∃ l ty,⌜l' = some l⌝ ∗ ⌜ty' = some ty⌝ ∗ ∃ he : A = ty.gt_A,(ty.gt_type (cast he x)).ty_own .Shr l)
def initialized {A : Type} (name : String) (x : A) : IProp GF :=
  initialized_raw name x (GlobalG.global_locs (GF := GF) !! name) (GlobalG.global_initialized_types (GF := GF))[name]?
@[li_instance] instance (priority := 1001 - 0) initialized_persistent {A : Type} (name : String) (x : A) : Persistent (initialized (GF := GF) name x) := by
  dsimp only [initialized,initialized_raw]; infer_instance
@[li_instance] instance (priority := 1001 - 0) initialized_intro_persistent {A : Type} (name : String) (x : A) :
    IntroPersistent (initialized (GF := GF) name x) (initialized name x) where
  ip_persistent := by iintro #H; iintro !>; iexact H

theorem simplify_global_with_type_hyp (name : String) (β : OwnState) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(∀ l,⌜GlobalG.global_locs (GF := GF) !! name = some l⌝ -∗ ty.ty_own β l -∗ M.li_modal T) ⊢
      simplify_hyp (global_with_type name β ty) M T := by
  unfold simplify_hyp global_with_type
  iintro HT ⟨%l,%hl,H⟩; iapply HT $$ %l %hl H
/-- globals.v:47, `[instance simplify_global_with_type_hyp with 0%N]`; cost 0. -/
@[reducible] def simplify_global_with_type_hyp_inst := [instance simplify_global_with_type_hyp with 0]
attribute [instance 1001 - 0, li_instance] simplify_global_with_type_hyp_inst

theorem simplify_global_with_type_goal (name : String) (β : OwnState) (ty : RefinedType GF) (l : loc)
    [hl : TCFastDone (GlobalG.global_locs (GF := GF) !! name = some l)] (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own β l ∗ T) ⊢ simplify_goal M (global_with_type name β ty) T := by
  have hl := hl.tc_fast_done
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  unfold global_with_type
  iintro ⟨H,HT⟩; iframe HT; iexists l; iframe H %hl
/-- globals.v:55, `[instance simplify_global_with_type_goal with 0%N]`; cost 2 (the `TCFastDone` premise, through
which `l` is determined: Coq's `fast_done` instantiates it, `TCFastDone`'s argument being a `semiOutParam`). -/
@[reducible] def simplify_global_with_type_goal_inst := [instance simplify_global_with_type_goal with 0]
attribute [instance 1001 - 2, li_instance] simplify_global_with_type_goal_inst

theorem simplify_initialized_hyp {A : Type} (x : A) (name : String) (ty : GlobalType GF) (l : loc)
    (M : LiModal GF) [hl : TCFastDone (GlobalG.global_locs (GF := GF) !! name = some l)]
    [ht : TCFastDone ((GlobalG.global_initialized_types (GF := GF))[name]? = some ty)] (T : IProp GF) :
    iprop(∃ he : A = ty.gt_A,(ty.gt_type (cast he x)).ty_own .Shr l -∗ M.li_modal T) ⊢
      simplify_hyp (initialized name x) M T := by
  have hl := hl.tc_fast_done; have ht := ht.tc_fast_done
  unfold simplify_hyp initialized initialized_raw
  iintro ⟨%he,HT⟩ ⟨%l',%ty',%hl',%ht',%he',H⟩
  have heL : l' = l := Option.some.inj (hl'.symm.trans hl)
  have heT : ty' = ty := Option.some.inj (ht'.symm.trans ht)
  subst l' ty'
  have hh : he' = he := Subsingleton.elim _ _
  subst he'
  iapply HT $$ H
/-- globals.v:68, `[instance simplify_initialized_hyp with 0%N]`; cost 4 (the two `TCFastDone` premises, through which
`l` and `ty` are determined, as above). -/
@[reducible] def simplify_initialized_hyp_inst := [instance simplify_initialized_hyp with 0]
attribute [instance 1001 - 4, li_instance] simplify_initialized_hyp_inst

theorem initialized_intro {A : Type} (ty : GlobalType GF) (name : String) (l : loc) (x : A)
    (hl : GlobalG.global_locs (GF := GF) !! name = some l)
    (ht : (GlobalG.global_initialized_types (GF := GF))[name]? = some ty) :
    iprop(∃ he : A = ty.gt_A,(ty.gt_type (cast he x)).ty_own .Shr l) ⊢ initialized name x := by
  unfold initialized initialized_raw
  iintro H; iexists l,ty; iframe H %hl %ht

theorem simplify_initialized_goal {A : Type} (x : A) (name : String) (l : loc) (ty : GlobalType GF)
    (M : LiModal GF) [hl : TCFastDone (GlobalG.global_locs (GF := GF) !! name = some l)]
    [ht : TCFastDone ((GlobalG.global_initialized_types (GF := GF))[name]? = some ty)] (T : IProp GF) :
    iprop(∃ he : A = ty.gt_A,(ty.gt_type (cast he x)).ty_own .Shr l ∗ T) ⊢ simplify_goal M (initialized name x) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨%he,H,HT⟩; iframe HT
  iapply initialized_intro ty name l x hl.tc_fast_done ht.tc_fast_done
  iexists he; iexact H
/-- globals.v:87, `[instance simplify_initialized_goal with 0%N]`; cost 4 (the two `TCFastDone` premises, as
above). -/
@[reducible] def simplify_initialized_goal_inst := [instance simplify_initialized_goal with 0]
attribute [instance 1001 - 4, li_instance] simplify_initialized_goal_inst

/-- globals.v:92; `Typeclasses Opaque` (line 115): a `def`. -/
def FindInitialized (name : String) (A : Type) : FindInContextInfo GF := ⟨A,initialized name⟩
@[li_instance] instance (priority := 1001 - 0) related_to_initialized {B : Type} (name : String) (A : Type) (x : B → A) :
    RelatedTo (fun y => initialized (GF := GF) name (x y)) := ⟨FindInitialized name A⟩
theorem find_in_context_initialized (name : String) (A : Type) (T : A → IProp GF) :
    iprop(∃ x,initialized name x ∗ T x) ⊢ find_in_context (FindInitialized name A) T := .rfl
/-- globals.v:102, `[instance find_in_context_initialized with FICSyntactic]` at `| 1`; cost 1. -/
@[reducible] def find_in_context_initialized_inst := [instance find_in_context_initialized with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_initialized_inst

theorem subsume_initialized (M : LiModal GF) {A B : Type} (name : String) (x1 : A) (x2 : B → A) (T : B → IProp GF) :
    iprop(∃ y,⌜x1 = x2 y⌝ ∗ T y) ⊢ subsume (initialized name x1) M (fun y => initialized name (x2 y)) T := by
  unfold subsume
  iintro ⟨%y,%hy,HT⟩ H
  subst x1
  iapply M.li_modal_intro; iexists y; iframe H HT
/-- globals.v:110, `[instance subsume_initialized]`; cost 0. -/
@[reducible] def subsume_initialized_inst := [instance subsume_initialized]
attribute [instance 1001 - 0, li_instance] subsume_initialized_inst
end RefinedC.Typing
