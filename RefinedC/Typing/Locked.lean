import RefinedC.Typing.ProgramContext
import RefinedC.Typing.Annotations
import Iris.Algebra.LeibnizSet
import Iris.Std.GenSetsInstances
/-!
FOLLOWED: RefinedC 2e89846b, typing/locked.v (BSD). The ghost state (iris-lean's `Auth`/`Excl` over the port's
`gset`, `subG` as `ElemG` memberships by the dictionary), the lock token and the locked type, their rules, the
registrations through `i2p` at upstream's costs and `type_subsume_lock_token` in upstream's `:-` syntax with its
`iterate:` loop and `find_in_context` query over the sigma descriptor. The private lemmas are proof tooling.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.Algebra Iris.BI Iris.ProofMode

def lockN : Namespace := ndot nroot "lockN"
abbrev lock_id := GName
abbrev lock_elements (s : gset String) := Iris.Std.FiniteSet.toList s
abbrev LockSetR := DisjointLeibnizSet (gset String)
class LockG (GF : BundledGFunctors) where
  lock_inG : ElemG GF (constOF (Auth LockSetR))
  lock_excl_inG : ElemG GF (constOF (Excl Unit))
attribute [reducible,instance] LockG.lock_inG LockG.lock_excl_inG

def lockGF : BundledGFunctors
  | 0 => ⟨constOF (Auth LockSetR)⟩
  | 1 => ⟨constOF (Excl Unit)⟩
  | _ => ⟨constOF Unit⟩
instance lockGF_pre : LockG lockGF where
  lock_inG := ⟨0,rfl⟩
  lock_excl_inG := ⟨1,rfl⟩
abbrev subG_lockG {GF : BundledGFunctors} [h1 : ElemG GF (constOF (Auth LockSetR))]
    [h2 : ElemG GF (constOF (Excl Unit))] : LockG GF := ⟨h1,h2⟩
variable {GF : BundledGFunctors} [LockG GF]
def lock_token (γ : lock_id) (l : List String) : IProp GF := iprop(∃ s : gset String,
  ⌜l.Perm (lock_elements s)⌝ ∗ iOwn (F := constOF (Auth LockSetR)) γ (Auth.auth (.own 1) (.valid s)))
@[li_instance] instance (priority := 1001 - 0) lock_token_timeless (γ : lock_id) (l : List String) : Timeless (lock_token (GF := GF) γ l) := by
  unfold lock_token
  refine @BI.exists_timeless _ _ _ _ ?_
  intro s
  haveI : Timeless (iOwn (F := constOF (Auth LockSetR)) (GF := GF) γ (Auth.auth (.own 1) (.valid s))) := iOwn_timeless
  infer_instance

theorem lock_token_exclusive (γ : GName) (l1 l2 : List String) :
    lock_token (GF := GF) γ l1 -∗ lock_token γ l2 -∗ iprop(False) := by
  unfold lock_token
  iintro ⟨%s1,_,H1⟩ ⟨%s2,_,H2⟩
  ihave H := iOwn_op.mpr $$ [H1 H2]
  · iframe H1 H2
  ihave H := iOwn_cmraValid $$ H
  icases internalCmraValid_discrete (A := Auth LockSetR) $$ H with %hv
  exact pure_intro (Auth.auth_op_valid.mp hv)

theorem alloc_lock_token : ⊢@{IProp GF} |==> ∃ γ,lock_token γ [] := by
  imod iOwn_alloc (F := constOF (Auth LockSetR)) (Auth.auth (.own 1) (.valid ∅))
    (Auth.auth_valid.mpr DisjointLeibnizSet.valid_set) with ⟨%γ,H⟩
  imodintro; iexists γ
  unfold lock_token
  iexists (∅ : gset String); iframe H
  exact pure_intro (by simp only [lock_elements,Iris.Std.FiniteSet.toList_empty]; exact List.Perm.refl [])

@[li_instance] instance (priority := 1001 - 0) related_to_lock_token {A : Type} (γ : GName) (l : A → List String) :
    RelatedTo (fun y => lock_token (GF := GF) γ (l y)) := ⟨FindDirect (lock_token γ)⟩
variable [TypeG GF]
def tylocked_ex {A : Type} (γ : lock_id) (n : String) (x : A) (ty : A → RefinedType GF) : RefinedType GF where
  ty_has_op_type := (ty x).ty_has_op_type
  ty_own β l := match β with
    | .Own => (ty x).ty_own .Own l
    | .Shr => iprop(∃ γ', inv lockN
      (iprop((∃ x',(ty x').ty_own .Own l ∗ iOwn (F := constOF (Excl Unit)) γ' (.excl ())) ∨
        iOwn (F := constOF (Auth LockSetR)) γ (Auth.frag (.valid {n})))))
  ty_own_val := (ty x).ty_own_val
  ty_share l E _ := by
    iintro H
    imod iOwn_alloc (F := constOF (Excl Unit)) (.excl ()) trivial with ⟨%γ',Hown⟩
    imod inv_alloc (N := lockN) (E := E) (iprop((∃ x',(ty x').ty_own .Own l ∗ iOwn (F := constOF (Excl Unit)) γ' (.excl ())) ∨
      iOwn (F := constOF (Auth LockSetR)) γ (Auth.frag (.valid {n})))) $$ [H Hown] with Hinv
    · iintro !>; ileft; iexists x; iframe H Hown
    imodintro; dsimp only; iexists γ'; iexact Hinv
  ty_shr_pers _ := inferInstance
  ty_aligned := (ty x).ty_aligned
  ty_size_eq := (ty x).ty_size_eq
  ty_deref := (ty x).ty_deref
  ty_ref := (ty x).ty_ref
  ty_memcast_compat := (ty x).ty_memcast_compat

theorem tylocked_simplify_hyp_place {A : Type} (γ : lock_id) (n : String) (x : A)
    (ty : A → RefinedType GF) (l : loc) (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own .Own l -∗ M.li_modal T) ⊢ simplify_hyp ((tylocked_ex γ n x ty).ty_own .Own l) M T := .rfl
/-- locked.v:75, `[instance tylocked_simplify_hyp_place with 0%N]`; cost 0. -/
@[reducible] def tylocked_simplify_hyp_place_inst := [instance tylocked_simplify_hyp_place with 0]
attribute [instance 1001 - 0, li_instance] tylocked_simplify_hyp_place_inst

theorem tylocked_simplify_goal_place {A : Type} (γ : lock_id) (n : String) (x : A)
    (ty : A → RefinedType GF) (l : loc) (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own .Own l ∗ T) ⊢ simplify_goal M ((tylocked_ex γ n x ty).ty_own .Own l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨H,HT⟩; iframe HT
  dsimp only [tylocked_ex]; iexact H
/-- locked.v:82, `[instance tylocked_simplify_goal_place with 0%N]`; cost 0. -/
@[reducible] def tylocked_simplify_goal_place_inst := [instance tylocked_simplify_goal_place with 0]
attribute [instance 1001 - 0, li_instance] tylocked_simplify_goal_place_inst

theorem tylocked_subsume {A B : Type} (M : LiModal GF) (γ : lock_id) (n : String) (x1 : A) (x2 : B → A)
    (ty : A → RefinedType GF) (l : loc) (β : OwnState) (T : B → IProp GF) :
    iprop(∃ y,⌜β = .Own → x1 = x2 y⌝ ∗ T y) ⊢
      subsume ((tylocked_ex γ n x1 ty).ty_own β l) M (fun y => (tylocked_ex γ n (x2 y) ty).ty_own β l) T := by
  unfold subsume
  iintro ⟨%y,%he,HT⟩ H
  iapply M.li_modal_intro; iexists y; iframe HT
  cases β with
  | Own => rw [he rfl]; iexact H
  | Shr => dsimp only [tylocked_ex]; iexact H
/-- locked.v:89, `[instance tylocked_subsume]` at `| 10`; cost 10. -/
@[reducible] def tylocked_subsume_inst := [instance tylocked_subsume]
attribute [instance 1001 - 10, li_instance] tylocked_subsume_inst

def tylocked_ex_token {A : Type} (γ : lock_id) (n : String) (l : loc) (β : OwnState)
    (ty : A → RefinedType GF) : IProp GF := iprop(∀ E x,⌜(↑lockN : CoPset) ⊆ E⌝ -∗
      (ty x).ty_own .Own l ={E}=∗ (tylocked_ex γ n x ty).ty_own β l ∗
        iOwn (F := constOF (Auth LockSetR)) γ (Auth.frag (.valid {n})))
class WithLockId (ty : RefinedType GF) (γ : lock_id) : Prop where
  with_lock_id : True
abbrev tylocked (γ : lock_id) (n : String) (ty : RefinedType GF) := tylocked_ex γ n () (fun _ => ty)
abbrev tylocked_token (γ : lock_id) (n : String) (l : loc) (β : OwnState) (ty : RefinedType GF) :=
  tylocked_ex_token γ n l β (fun _ : Unit => ty)
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.Algebra Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [LockG GF] [TypeG GF]
private theorem lock_set_add_perm (n : String) (l : List String) (s : gset String)
    (hp : l.Perm (lock_elements s)) (hn : n ∉ l) : (n :: l).Perm (lock_elements (({n} : gset String) ∪ s)) := by
  have hd : Iris.Std.Disjoint.disjoint ({n} : gset String) s := by
    intro x hx
    have he := Iris.Std.LawfulSet.mem_singleton.mp hx.1
    subst x
    exact hn (hp.mem_iff.mpr (Iris.Std.LawfulFiniteSet.mem_toList.mpr hx.2))
  have he := Iris.Std.FiniteSet.toList_union_perm hd
  have hs : (lock_elements (({n} : gset String) ∪ s)).Perm (n :: (lock_elements s)) := by
    simpa only [lock_elements,Iris.Std.FiniteSet.toList_singleton,List.singleton_append] using he
  exact (List.Perm.cons n hp).trans hs.symm

private theorem lock_set_remove_perm (n : String) (l : List String) (s : gset String)
    (hp : (n :: l).Perm (lock_elements s)) : l.Perm (lock_elements (s \ ({n} : gset String))) := by
  have hn : n ∈ s := Iris.Std.LawfulFiniteSet.mem_toList.mp (hp.mem_iff.mp (List.mem_cons_self))
  have hd : Iris.Std.Disjoint.disjoint ({n} : gset String) (s \ ({n} : gset String)) := by
    intro x hx
    exact (Iris.Std.LawfulSet.mem_diff.mp hx.2).2 hx.1
  have he : ({n} : gset String) ∪ (s \ ({n} : gset String)) = s := by
    apply Std.ExtTreeSet.ext_mem
    intro x
    rw [Iris.Std.LawfulSet.mem_union,Iris.Std.LawfulSet.mem_diff,Iris.Std.LawfulSet.mem_singleton]
    constructor
    · rintro (rfl | ⟨hx,_⟩); exact hn; exact hx
    · intro hx; by_cases he : x = n
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
  have hu := Iris.Std.FiniteSet.toList_union_perm hd
  have hu' : (lock_elements s).Perm (n :: (lock_elements (s \ ({n} : gset String)))) := by
    simpa only [lock_elements,he,Iris.Std.FiniteSet.toList_singleton,List.singleton_append] using hu
  exact List.Perm.cons_inv (hp.trans hu')

theorem locked_open {A : Type} (n : String) (s : List String) (l : loc) (γ : lock_id) (x : A)
    (ty : A → RefinedType GF) (β : OwnState) (E : CoPset) (hn : n ∉ s) (hE : (↑lockN : CoPset) ⊆ E) :
    (tylocked_ex γ n x ty).ty_own β l -∗ lock_token γ s ={E}=∗
      ▷ ∃ x',(ty x').ty_own .Own l ∗ lock_token γ (n :: s) ∗ tylocked_ex_token γ n l β ty ∗ ⌜β = .Own → x = x'⌝ := by
  letI : Inhabited A := ⟨x⟩
  iintro Hl Hlock
  isimp only [lock_token] at Hlock
  icases Hlock with ⟨%st,%hp,Hown⟩
  have hd : Iris.Std.Disjoint.disjoint ({n} : gset String) st := by
    intro y hy
    have he := Iris.Std.LawfulSet.mem_singleton.mp hy.1
    subst y
    exact hn (hp.mem_iff.mpr (Iris.Std.LawfulFiniteSet.mem_toList.mpr hy.2))
  imod iOwn_update (F := constOF (Auth LockSetR))
    (Auth.auth_update_alloc (DisjointLeibnizSet.localUpdate_alloc_empty_of_disj st {n} hd)) $$ Hown with Hown
  ihave ⟨Hown,Hn⟩ := iOwn_op.mp $$ Hown
  ihave Hlock : lock_token γ (n :: s) $$ [Hown]
  · unfold lock_token; iexists ({n} : gset String) ∪ st; iframe Hown
    exact pure_intro (lock_set_add_perm n s st hp hn)
  cases β with
  | Own =>
    isimp only [tylocked_ex] at Hl
    imodintro; iintro !>; iexists x; iframe Hl Hlock
    isplit
    · unfold tylocked_ex_token
      iintro %E' %x' _ H
      imodintro; dsimp only [tylocked_ex]; iframe H Hn
    · exact pure_intro (fun _ => rfl)
  | Shr =>
    isimp only [tylocked_ex] at Hl
    icases Hl with ⟨%γ',#Hinv⟩
    imod inv_acc hE $$ Hinv with ⟨H,Hclose⟩
    icases H with (⟨%x',Hl,Hexcl⟩ | >Hn2)
    · imod Hclose $$ [Hn] with -
      · iintro !>; iright; iexact Hn
      imodintro; iintro !>; iexists x'; iframe Hl Hlock
      isplit
      · unfold tylocked_ex_token
        iintro %E' %x'' %hE' Hl
        imod inv_acc hE' $$ Hinv with ⟨H,Hclose⟩
        icases H with (⟨%_,_,>Hexcl2⟩ | >Hn)
        · ihave Hbad := iOwn_cmraValid_op $$ [Hexcl Hexcl2]
          · iframe Hexcl Hexcl2
          icases internalCmraValid_discrete (A := Excl Unit) $$ Hbad with %hbad
          exact hbad.elim
        · imod Hclose $$ [Hl Hexcl] with -
          · iintro !>; ileft; iexists x''; iframe Hl Hexcl
          imodintro; iframe Hn
          dsimp only [tylocked_ex]; iexists γ'; iexact Hinv
      · exact pure_intro (fun h => OwnState.noConfusion h)
    · ihave Hbad := iOwn_cmraValid_op $$ [Hn Hn2]
      · iframe Hn Hn2
      icases internalCmraValid_discrete (A := Auth LockSetR) $$ Hbad with %hbad
      have hdis := DisjointLeibnizSet.valid_op_iff_disj.mp (Auth.frag_op_valid.mp hbad)
      exact (hdis n ⟨Iris.Std.LawfulSet.mem_singleton.mpr rfl,Iris.Std.LawfulSet.mem_singleton.mpr rfl⟩).elim

theorem locked_close {A : Type} (n : String) (s : List String) (l : loc) (γ : lock_id) (x : A)
    (ty : A → RefinedType GF) (β : OwnState) (E : CoPset) (hE : (↑lockN : CoPset) ⊆ E) :
    tylocked_ex_token γ n l β ty -∗ (ty x).ty_own .Own l -∗ lock_token γ (n :: s) ={E}=∗
      lock_token γ s ∗ (tylocked_ex γ n x ty).ty_own β l := by
  iintro Htok Hl Hlock
  isimp only [tylocked_ex_token] at Htok
  imod Htok $$ %E %x %hE Hl with ⟨Hl,Hn⟩
  isimp only [lock_token] at Hlock
  icases Hlock with ⟨%st,%hp,Hown⟩
  imod iOwn_update_op (F := constOF (Auth LockSetR))
    (Auth.auth_update_dealloc (DisjointLeibnizSet.localUpdate_dealloc (X := st) (Y := {n}))) $$ [Hown Hn] with Hown
  · iframe Hown Hn
  imodintro; iframe Hl
  unfold lock_token; iexists st \ ({n} : gset String); iframe Hown
  exact pure_intro (lock_set_remove_perm n s st hp)

theorem annot_unlock {A : Type} (l : loc) (β : OwnState) (γ : lock_id) (n : String)
    (ty : A → RefinedType GF) (x : A) (T : IProp GF) :
    find_in_context (FindDirect (lock_token γ)) (fun (s : List String) => iprop(⌜n ∉ s⌝ ∗ ∀ x',
      lock_token γ (n :: s) -∗ tylocked_ex_token γ n l β ty -∗ ⌜β = .Own → x = x'⌝ -∗ (ty x').ty_own .Own l -∗ T)) ⊢
      typed_annot_stmt LockAnnot.UnlockA l ((tylocked_ex γ n x ty).ty_own β l) T := by
  unfold find_in_context FindDirect typed_annot_stmt
  iintro ⟨%s,Hs,%hn,HT⟩ H
  imod locked_open n s l γ x ty β ⊤ hn CoPset.subseteq_top $$ H Hs with Htok
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  iintro !>
  icases Htok with ⟨%x',Hl,Hs,Htok,%he⟩
  iapply HT $$ %x' Hs Htok %he Hl
/-- locked.v:161, `[instance annot_unlock]`; cost 0. -/
@[reducible] def annot_unlock_inst := [instance annot_unlock]
attribute [instance 1001 - 0, li_instance] annot_unlock_inst
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [LockG GF] [TypeG GF]
/-- locked.v:167: upstream's statement — the `iterate:` loop over the token's names, each step querying the context
through `FindDirect` on the sigma `(B : Type) × loc × OwnState × (B → RefinedType GF)` (Coq's `{A : Type & loc *
own_state * (A → type)}`, a `Type 1`: the universe parameter on `FindInContextInfo`); `(={⊤}=)` is `lm_fupd ⊤`. -/
theorem type_subsume_lock_token {A : Type} (γ : lock_id) (s : List String) (T : A → IProp GF) :
    subsume (lock_token γ s) (lm_fupd ⊤) (fun _ : A => lock_token γ []) T :-
      iterate: s {{t T,
        (⟨B, l2, β, ty⟩ : (B : Type) × loc × OwnState × (B → RefinedType GF)) ← find_in_context (FindDirect
          (fun (⟨B, l2, β, ty⟩ : (B : Type) × loc × OwnState × (B → RefinedType GF)) =>
            tylocked_ex_token (A := B) γ t l2 β ty));
        ∃ x, exhale ((ty x).ty_own .Own l2); inhale ((tylocked_ex (A := B) γ t x ty).ty_own β l2); return T}};
      ∃ x, return T x := by
  liFromSyntaxProof
  dsimp only [find_in_context, FindDirect]
  unfold subsume
  dsimp only [lm_fupd]
  induction s with
  | nil =>
    dsimp only [List.foldr_nil]
    iintro ⟨%x,HT⟩ Hlock
    imodintro; iexists x; iframe
  | cons n s ih =>
    dsimp only [List.foldr_cons]
    iintro ⟨%p,Htok,%x,Hl,HT⟩ Hlock
    obtain ⟨B,l2,β,ty⟩ := p
    dsimp only
    imod locked_close n s l2 γ x ty β ⊤ CoPset.subseteq_top $$ Htok Hl Hlock with ⟨Hlock,Hl⟩
    ihave HT := HT $$ Hl
    iapply ih $$ HT Hlock
/-- locked.v:185, `[instance type_subsume_lock_token]`; cost 0. -/
@[reducible] def type_subsume_lock_token_inst := [instance type_subsume_lock_token]
attribute [instance 1001 - 0, li_instance] type_subsume_lock_token_inst
end RefinedC.Typing
