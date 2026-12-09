import RefinedC.Typing.Exist
import RefinedC.Typing.Constrained

/-!
FOLLOWED: RefinedC 2e89846b, typing/fixpoint.v (BSD).
The source greatest post-fixed-point construction, all unfold/Proper laws and
the three completed test declarations. Upstream's seal (`type_fixpoint_aux`, which keeps unification from unfolding
`type_fixpoint`) is `@[irreducible]` on `type_fixpoint`, `type_fixpoint_unseal` its `seal_eq`;
the counterpart and ownership assertions are unchanged. TypeMono is an explicit
pointwise law, and TypeEquiv retains precisely ownership/value equivalence.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF] {A : Type}

def type_fixpoint_def (T : (A → RefinedType GF) → A → RefinedType GF) (x : A) : RefinedType GF :=
  ty_of_rty (tyexists (fun ty : A → RefinedType GF => constrained (ty x) (iprop(⌜∀ x,TypeLe (ty x) (T ty x)⌝))))
/-- fixpoint.v:8–9: `type_fixpoint_aux : seal (@type_fixpoint_def)` and `type_fixpoint := type_fixpoint_aux.(unseal)`;
the seal is `@[irreducible]` (unification does not unfold it; `type_fixpoint_unseal` does). -/
@[irreducible] def type_fixpoint (T : (A → RefinedType GF) → A → RefinedType GF) (x : A) : RefinedType GF :=
  type_fixpoint_def T x
/-- fixpoint.v:11 (the seal's `seal_eq`). -/
theorem type_fixpoint_unseal : @type_fixpoint GF _ A = @type_fixpoint_def GF _ A := by
  unfold type_fixpoint; rfl

theorem type_fixpoint_own_eq (T : (A → RefinedType GF) → A → RefinedType GF) (x : A) (l : loc) (β : OwnState) :
    (type_fixpoint T x).ty_own β l ⊣⊢ iprop(∃ ty,⌜∀ x,TypeLe (ty x) (T ty x)⌝ ∗ (ty x).ty_own β l) := by
  rw [type_fixpoint_unseal]
  dsimp only [type_fixpoint_def,ty_of_rty,tyexists,with_refinement_mk, tyexists, tyexists_type]
  rw [ty_exists_rty_eq]
  dsimp only [ty_exists_rty_def,constrained,own_constrained,persistent_own_constraint]
  constructor
  · iintro ⟨%ty,Hl,#H⟩; iexists ty; icases H with %h; iframe Hl %h
  · iintro ⟨%ty,%h,Hl⟩; iexists ty; iframe Hl; iintro !>; exact pure_intro h

theorem type_fixpoint_own_val_eq (T : (A → RefinedType GF) → A → RefinedType GF) (x : A) (v : val) :
    (type_fixpoint T x).ty_own_val v ⊣⊢ iprop(∃ ty,⌜∀ x,TypeLe (ty x) (T ty x)⌝ ∗ (ty x).ty_own_val v) := by
  rw [type_fixpoint_unseal]
  dsimp only [type_fixpoint_def,ty_of_rty,tyexists,with_refinement_mk, tyexists, tyexists_type]
  rw [ty_exists_rty_eq]
  dsimp only [ty_exists_rty_def,constrained,own_constrained,persistent_own_constraint]
  constructor
  · iintro ⟨%ty,Hv,#H⟩; iexists ty; icases H with %h; iframe Hv %h
  · iintro ⟨%ty,%h,Hv⟩; iexists ty; iframe Hv; iintro !>; exact pure_intro h

theorem type_fixpoint_greatest (T : (A → RefinedType GF) → A → RefinedType GF) (ty : A → RefinedType GF)
    (h : ∀ x,TypeLe (ty x) (T ty x)) (x : A) : TypeLe (ty x) (type_fixpoint T x) := by
  constructor
  · intro β l; rw [(type_fixpoint_own_eq T x l β).to_eq]; iintro H; iexists ty; iframe H %h
  · intro v; rw [(type_fixpoint_own_val_eq T x v).to_eq]; iintro H; iexists ty; iframe H %h

theorem type_fixpoint_unfold_1 (T : (A → RefinedType GF) → A → RefinedType GF) [hm : TypeMono T] (x : A) :
    TypeLe (type_fixpoint T x) (T (type_fixpoint T) x) := by
  constructor
  · intro β l
    rw [(type_fixpoint_own_eq T x l β).to_eq]
    iintro ⟨%ty,%hle,H⟩
    iapply (hm.mono ty (type_fixpoint T) (type_fixpoint_greatest T ty hle) x).own β l
    iapply (hle x).own β l $$ H
  · intro v
    rw [(type_fixpoint_own_val_eq T x v).to_eq]
    iintro ⟨%ty,%hle,H⟩
    iapply (hm.mono ty (type_fixpoint T) (type_fixpoint_greatest T ty hle) x).value v
    iapply (hle x).value v $$ H

theorem type_fixpoint_unfold_2 (T : (A → RefinedType GF) → A → RefinedType GF) [hm : TypeMono T] (x : A) :
    TypeLe (T (type_fixpoint T) x) (type_fixpoint T x) :=
  type_fixpoint_greatest T (T (type_fixpoint T))
    (hm.mono (type_fixpoint T) (T (type_fixpoint T)) (type_fixpoint_unfold_1 T)) x

theorem type_fixpoint_unfold (T : (A → RefinedType GF) → A → RefinedType GF) (x : A) [hm : TypeMono T] :
    TypeEquiv (type_fixpoint T x) (T (type_fixpoint T) x) :=
  Iris.Std.antisymm (type_fixpoint_unfold_1 T x) (type_fixpoint_unfold_2 T x)

theorem type_fixpoint_unfold2 (T : (A → RefinedType GF) → A → RefinedType GF) (x : A) [hm : TypeMono T] :
    TypeEquiv (T (type_fixpoint T) x) (T (T (type_fixpoint T)) x) :=
  Iris.Std.antisymm (hm.mono _ _ (type_fixpoint_unfold_1 T) x) (hm.mono _ _ (type_fixpoint_unfold_2 T) x)

private theorem fixpoint_le (T1 T2 : (A → RefinedType GF) → A → RefinedType GF)
    (h : ∀ f x,TypeLe (T1 f x) (T2 f x)) (x : A) : TypeLe (type_fixpoint T1 x) (type_fixpoint T2 x) := by
  constructor
  · intro β l
    rw [(type_fixpoint_own_eq T1 x l β).to_eq,(type_fixpoint_own_eq T2 x l β).to_eq]
    iintro ⟨%ty,%hle,H⟩; iexists ty; iframe H
    exact pure_intro (fun y => type_le_trans (hle y) (h ty y))
  · intro v
    rw [(type_fixpoint_own_val_eq T1 x v).to_eq,(type_fixpoint_own_val_eq T2 x v).to_eq]
    iintro ⟨%ty,%hle,H⟩; iexists ty; iframe H
    exact pure_intro (fun y => type_le_trans (hle y) (h ty y))

theorem type_fixpoint_proper (x1 x2 : A) (T1 T2 : (A → RefinedType GF) → A → RefinedType GF)
    (he : x1 = x2) (h : ∀ f x,TypeEquiv (T1 f x) (T2 f x)) :
    TypeEquiv (type_fixpoint T1 x1) (type_fixpoint T2 x2) := by
  subst x2
  exact Iris.Std.antisymm (fixpoint_le T1 T2 (fun f x => type_le_of_equiv (h f x)) x1)
    (fixpoint_le T2 T1 (fun f x => type_le_of_equiv (type_equiv_symm (h f x))) x1)

def fixpoint_test_rec (own_ptr : RefinedType GF → RefinedType GF) (self : Nat → RefinedType GF) (n : Nat) : RefinedType GF :=
  own_ptr (self (n+1))
/-- fixpoint.v:103, `Global Instance fixpoint_test_rec_ne` under `Section test`'s `` `{!Proper ((⊑) ==> (⊑)) own_ptr} ``.
A theorem here, Lean-forced: that premise is the dictionary's pointwise law for `own_ptr`, not a class, so Lean cannot
register the item (cost 1 in upstream). -/
theorem fixpoint_test_rec_ne (own_ptr : RefinedType GF → RefinedType GF)
    (h : ∀ t1 t2,TypeLe t1 t2 → TypeLe (own_ptr t1) (own_ptr t2)) : TypeMono (fixpoint_test_rec own_ptr) :=
  ⟨fun f g hh n => h (f (n+1)) (g (n+1)) (hh (n+1))⟩
def fixpoint_test (own_ptr : RefinedType GF → RefinedType GF) : RType GF Nat := ⟨type_fixpoint (fixpoint_test_rec own_ptr)⟩
end RefinedC.Typing
