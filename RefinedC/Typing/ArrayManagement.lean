import RefinedC.Typing.ArrayStorage
/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:127–135,280–295,316–327,501–558,629–642,896–919 (BSD).
The rules upstream states in its `:-` syntax are stated so (`liFromSyntax` opens their proofs); `subsume_array` and
`subsume_sized_array` quantify upstream's `sep_list id type [] …` (lithium/definitions.v:345); the `[instance …]`
definitions are instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
/-- Upstream's `sep_list id type [] tys (λ i ty, (l offset{ly}ₗ i) ◁ₗ{β} ty)` with its empty ignore list unfolded; a proof
device. -/
private theorem sep_list_array_eq (id : SepListId) (tys : List (RefinedType GF)) (l : loc) (ly : layout) (β : OwnState) :
    sep_list id (RefinedType GF) [] tys (fun i ty => ty.ty_own β (l offset{ly}ₗ (i : Int))) =
      iprop(⌜tys.length = id.sep_list_len⌝ ∗ [∗list] i ↦ ty ∈ tys,ty.ty_own β (l offset{ly}ₗ (i : Int))) := by
  simp [sep_list]

theorem subsume_array_alloc_alive {A : Type} (M : LiModal GF) (l : loc) (ly : layout)
    (tys : List (RefinedType GF)) (β : OwnState) (T : A → IProp GF) :
    iprop(⌜0 < tys.length⌝ ∗ ∀ ty,⌜tys[0]? = some ty⌝ -∗ ty.ty_own β l -∗
      M.li_modal (iprop(alloc_alive_loc l ∗ ∃ x,T x))) ⊢
      subsume ((array ly tys).ty_own β l) M (fun _ : A => alloc_alive_loc l) T := by
  unfold subsume
  iintro ⟨%hn,HT⟩ H
  cases tys with
  | nil => cases hn
  | cons ty tys =>
    isimp only [array,BigSepL.bigSepL_cons.to_eq,Int.natCast_zero,offset_loc_0] at H
    icases H with ⟨_,_,H,_⟩
    ihave HM := HT $$ %ty %rfl H
    iapply M.li_modal_bind; iframe HM
    iintro ⟨Ha,%x,HT⟩
    iapply M.li_modal_intro; iexists x; iframe Ha HT
/-- array.v:135–136, `[instance subsume_array_alloc_alive]` at `| 10`. -/
@[reducible] def subsume_array_alloc_alive_inst := [instance subsume_array_alloc_alive]
attribute [instance 1001 - 10, li_instance] subsume_array_alloc_alive_inst

/-- array.v:280, in upstream's `:-` form. -/
theorem subsume_array_array_ptr {A : Type} (M : LiModal GF) (β : OwnState) (l : loc) (ly : layout)
    (idx : A → Int) (len : A → Nat) (tys : List (RefinedType GF)) (T : A → IProp GF) :
    subsume ((array ly tys).ty_own β l) M (fun x => (array_ptr ly l (idx x) (len x)).ty_own β l) T :-
      inhale (array ly tys).ty_own β l;
      ‖M‖ ∃ x : A, exhale ⌜idx x = 0⌝;
      exhale ⌜len x = tys.length⌝;
      {T x} := by
  liFromSyntaxProof
  unfold subsume
  iintro HT H
  isimp only [array] at H
  icases H with ⟨%hly,#Hb,H⟩
  ihave HM := HT $$ [H]
  · dsimp only [array]; iframe Hb H %hly
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%hi,%hlen,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [hi,hlen]
  dsimp only [array_ptr,mk_array_layout,ly_mult]
  iframe Hb %hly
  isplit; exact pure_intro (offset_loc_0 l ly).symm
  exact pure_intro ⟨Int.le_refl 0,Int.natCast_nonneg _⟩
/-- array.v:293–294, `[instance subsume_array_array_ptr]` at `| 10`. -/
@[reducible] def subsume_array_array_ptr_inst := [instance subsume_array_array_ptr]
attribute [instance 1001 - 10, li_instance] subsume_array_array_ptr_inst

/-- array.v:316, with upstream's `sep_list id type [] tys1 (λ i ty, (l offset{ly1}ₗ i) ◁ₗ{β} ty)`. -/
theorem subsume_array {A : Type} (M : LiModal GF) (ly1 ly2 : layout) (tys1 : List (RefinedType GF))
    (tys2 : A → List (RefinedType GF)) (l : loc) (β : OwnState) (T : A → IProp GF) :
    iprop(⌜ly1 = ly2⌝ ∗ ∀ id : SepListId,
      subsume (sep_list id (RefinedType GF) [] tys1 (fun i ty => ty.ty_own β (l offset{ly1}ₗ (i : Int)))) M
        (fun x => sep_list id (RefinedType GF) [] (tys2 x) (fun i ty => ty.ty_own β (l offset{ly1}ₗ (i : Int)))) T) ⊢
      subsume ((array ly1 tys1).ty_own β l) M (fun x => (array ly2 (tys2 x)).ty_own β l) T := by
  dsimp only [subsume,array]
  iintro ⟨%hly,HT⟩ ⟨Hly,Hb,H⟩; subst ly2
  ihave HM := HT $$ %(⟨tys1.length⟩ : SepListId) [H]
  · rw [sep_list_array_eq]; iframe H; exact pure_intro rfl
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,H,HT⟩
  isimp only [sep_list_array_eq] at H
  icases H with ⟨%hlen,H⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  rw [hlen]; iframe Hly Hb H
/-- array.v:326, `[instance subsume_array]`; cost 0. -/
@[reducible] def subsume_array_inst := [instance subsume_array]
attribute [instance 1001 - 0, li_instance] subsume_array_inst

theorem subsume_array_ptr_alloc_alive {A : Type} (M : LiModal GF) (β : OwnState) (l : loc) (ly : layout)
    (base : loc) (idx : Int) (len : Nat) (T : A → IProp GF) :
    iprop(alloc_alive_loc base ∗ ∃ x,T x) ⊢
      subsume ((array_ptr ly base idx len).ty_own β l) M (fun _ : A => alloc_alive_loc l) T := by
  dsimp only [subsume,array_ptr]
  iintro ⟨Ha,%x,HT⟩ ⟨%hl,_⟩; subst l
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply alloc_alive_loc_mono base (base offset{ly}ₗ idx) rfl $$ Ha
/-- array.v:508–509, `[instance subsume_array_ptr_alloc_alive]` at `| 10`. -/
@[reducible] def subsume_array_ptr_alloc_alive_inst := [instance subsume_array_ptr_alloc_alive]
attribute [instance 1001 - 10, li_instance] subsume_array_ptr_alloc_alive_inst

/-- array.v:511, in upstream's `:-` form. -/
theorem simpl_goal_array_ptr (ly : layout) (base : loc) (idx1 idx2 : Int) (len : Nat) (β : OwnState)
    (M : LiModal GF) (T : IProp GF) :
    simplify_goal M ((array_ptr ly base idx2 len).ty_own β (base offset{ly}ₗ idx1)) T :-
      exhale ⌜idx1 = idx2⌝;
      exhale ⌜has_layout_loc (base offset{ly}ₗ idx1) ly⌝;
      exhale ⌜0 ≤ idx1 ∧ idx1 ≤ (len : Int)⌝;
      exhale loc_in_bounds base (mk_array_layout ly len).ly_size;
      {T} := by
  liFromSyntaxProof
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [array_ptr]
  iintro ⟨%he,Hly,Hi,Hb,HT⟩; subst idx2
  iframe HT; iframe Hly Hi Hb; exact pure_intro rfl
/-- array.v:519, `[instance simpl_goal_array_ptr with 50%N]`; cost 0. -/
@[reducible] def simpl_goal_array_ptr_inst := [instance simpl_goal_array_ptr with 50]
attribute [instance 1001 - 0, li_instance] simpl_goal_array_ptr_inst

theorem subsume_array_ptr {A : Type} (M : LiModal GF) (ly1 : layout) (ly2 : A → layout)
    (base1 : loc) (base2 : A → loc) (idx1 : Int) (idx2 : A → Int) (len1 : Nat) (len2 : A → Nat)
    (l : loc) (β : OwnState) (T : A → IProp GF) :
    iprop(∃ x,⌜ly1 = ly2 x⌝ ∗ ⌜base1 = base2 x⌝ ∗ ⌜idx1 = idx2 x⌝ ∗ ⌜len1 = len2 x⌝ ∗ T x) ⊢
      subsume ((array_ptr ly1 base1 idx1 len1).ty_own β l) M
        (fun x => (array_ptr (ly2 x) (base2 x) (idx2 x) (len2 x)).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%hly,%hb,%hi,%hn,HT⟩ H
  iapply M.li_modal_intro; iexists x
  dsimp only; rw [← hly,← hb,← hi,← hn]; iframe H HT
/-- array.v:527, `[instance subsume_array_ptr]`; cost 0. -/
@[reducible] def subsume_array_ptr_inst := [instance subsume_array_ptr]
attribute [instance 1001 - 0, li_instance] subsume_array_ptr_inst

/-- array.v:541, in upstream's `:-` form. -/
theorem simplify_hyp_array_ptr (ly : layout) (l : loc) (β : OwnState) (base : loc) (idx : Int) (len : Nat)
    (M : LiModal GF) (T : IProp GF) :
    simplify_hyp ((array_ptr ly base idx len).ty_own β l) M T :-
      inhale ⌜l = base offset{ly}ₗ idx⌝;
      inhale ⌜has_layout_loc (base offset{ly}ₗ idx) ly⌝;
      inhale loc_in_bounds base (mk_array_layout ly len).ly_size;
      ‖M‖ ∃ tys : List (RefinedType GF),
      exhale (array ly tys).ty_own β base;
      exhale ⌜0 ≤ idx ∧ idx < (tys.length : Int)⌝;
      ∀ ty : RefinedType GF,
      inhale ⌜tys[idx.toNat]? = some ty⌝;
      inhale (array ly (tys.set idx.toNat (place l))).ty_own β base;
      inhale ty.ty_own β l;
      ‖M‖ return T := by
  liFromSyntaxProof
  dsimp only [simplify_hyp,array_ptr]
  iintro HT ⟨%hl,%hly,_,Hb⟩
  subst l
  ihave HM := HT $$ %(Eq.refl _) %hly Hb
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%tys,H,%hi,HT⟩
  have hn : idx.toNat < tys.length := by omega
  let ty := tys[idx.toNat]
  have hty : tys[idx.toNat]? = some ty := List.getElem?_eq_some_iff.mpr ⟨hn,rfl⟩
  ihave ⟨Hty,H⟩ := array_get_type idx.toNat ly tys ty base β hty $$ H
  have he : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hi.1
  isimp only [he] at Hty H
  iapply HT $$ %ty %hty H Hty
/-- array.v:562–563, `[instance simplify_hyp_array_ptr with 50%N]` at `| 50`. -/
@[reducible] def simplify_hyp_array_ptr_inst := [instance simplify_hyp_array_ptr with 50]
attribute [instance 1001 - 50, li_instance] simplify_hyp_array_ptr_inst

theorem subsume_sized_array_array_ptr {A : Type} (M : LiModal GF) (β : OwnState) (l : loc) (ly : layout)
    (idx : A → Int) (alen : Nat) (len : A → Nat) (tys : List (RefinedType GF)) (T : A → IProp GF) :
    iprop((sized_array ly tys alen).ty_own β l -∗ M.li_modal (iprop(∃ x,⌜idx x = 0⌝ ∗ ⌜len x = tys.length⌝ ∗ T x))) ⊢
      subsume ((sized_array ly tys alen).ty_own β l) M (fun x => (array_ptr ly l (idx x) (len x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  ihave ⟨H,%hlen⟩ := (sized_array_own ly tys alen β l).mp $$ H
  have hs := subsume_array_array_ptr (GF := GF) M β l ly idx len tys T
  dsimp only [li.bind0, li.inhale, li.modal, li.exist, li.exhale] at hs
  unfold subsume at hs
  iapply hs $$ [HT] H
  iintro H
  iapply HT
  iapply (sized_array_own ly tys alen β l).mpr
  iframe H %hlen
/-- array.v:640–641, `[instance subsume_sized_array_array_ptr]` at `| 10`. -/
@[reducible] def subsume_sized_array_array_ptr_inst := [instance subsume_sized_array_array_ptr]
attribute [instance 1001 - 10, li_instance] subsume_sized_array_array_ptr_inst

/-- array.v:896, in upstream's `:-` form with its `where` class premise `CanSolve (len1 = len2)` and upstream's `sep_list`. -/
theorem subsume_sized_array {A : Type} (M : LiModal GF) (ly1 ly2 : layout) (tys1 : List (RefinedType GF))
    (tys2 : A → List (RefinedType GF)) (len1 len2 : Nat) (l : loc) (β : OwnState) [hc : CanSolve (len1 = len2)]
    (T : A → IProp GF) :
    subsume ((sized_array ly1 tys1 len1).ty_own β l) M (fun x => (sized_array ly2 (tys2 x) len2).ty_own β l) T :-
      exhale ⌜ly1 = ly2⌝;
      ∀ id : SepListId,
      x ← (sep_list id (RefinedType GF) [] tys1 (fun i ty => ty.ty_own β (l offset{ly1}ₗ (i : Int)))) :‖M‖>
          (fun x => sep_list id (RefinedType GF) [] (tys2 x) (fun i ty => ty.ty_own β (l offset{ly1}ₗ (i : Int))));
      return T x := by
  liFromSyntaxProof
  have he := hc.can_solve_proof
  subst len2
  dsimp only [subsume,sized_array]
  iintro ⟨%hly,HT⟩ ⟨Hly,%hlen,Hb,H⟩; subst ly2
  ihave HM := HT $$ %(⟨len1⟩ : SepListId) [H]
  · rw [sep_list_array_eq]; iframe H %hlen
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,H,HT⟩
  isimp only [sep_list_array_eq] at H
  icases H with ⟨%hlen',H⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  rw [hlen',hlen]; iframe Hly Hb H; exact pure_intro rfl
/-- array.v:918–919, `[instance subsume_sized_array]` at `| 8`. -/
@[reducible] def subsume_sized_array_inst := [instance subsume_sized_array]
attribute [instance 1001 - 8, li_instance] subsume_sized_array_inst
end RefinedC.Typing
