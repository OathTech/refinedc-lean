import RefinedC.Typing.TypeBase

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:541–631 (BSD).
The two relations omit operation types as in Coq. BI equivalence is equality on the candidate.
The dictionary: stdpp's `SqSubsetEq`/`Equiv` instances are `LE`/`HasEquiv`, `PreOrder` is
`Std.Refl` with `Trans`, `AntiSymm` is iris-lean's `Antisymmetric`, `Equivalence` is core's
structure; the Proper laws are pointwise theorems.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

structure TypeLe (ty1 ty2 : RefinedType GF) : Prop where
  own : ∀ β l, ty1.ty_own β l ⊢ ty2.ty_own β l
  value : ∀ v, ty1.ty_own_val v ⊢ ty2.ty_own_val v

structure TypeEquiv (ty1 ty2 : RefinedType GF) : Prop where
  own : ∀ β l, ty1.ty_own β l = ty2.ty_own β l
  value : ∀ v, ty1.ty_own_val v = ty2.ty_own_val v

@[li_instance] instance (priority := 1001 - 0) type_le : LE (RefinedType GF) := ⟨TypeLe⟩
@[li_instance] instance (priority := 1001 - 0) type_equiv : HasEquiv (RefinedType GF) := ⟨TypeEquiv⟩

theorem type_le_refl (ty : RefinedType GF) : TypeLe ty ty := ⟨fun _ _ => .rfl, fun _ => .rfl⟩
theorem type_le_trans {a b c : RefinedType GF} (h1 : TypeLe a b) (h2 : TypeLe b c) : TypeLe a c :=
  ⟨fun β l => (h1.own β l).trans (h2.own β l), fun v => (h1.value v).trans (h2.value v)⟩
theorem type_equiv_refl (ty : RefinedType GF) : TypeEquiv ty ty := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem type_equiv_symm {a b : RefinedType GF} (h : TypeEquiv a b) : TypeEquiv b a :=
  ⟨fun β l => (h.own β l).symm, fun v => (h.value v).symm⟩
theorem type_equiv_trans {a b c : RefinedType GF} (h1 : TypeEquiv a b) (h2 : TypeEquiv b c) : TypeEquiv a c :=
  ⟨fun β l => (h1.own β l).trans (h2.own β l), fun v => (h1.value v).trans (h2.value v)⟩
@[li_instance] instance (priority := 1001 - 0) type_equiv_antisym : Iris.Std.Antisymmetric (TypeEquiv (GF := GF)) TypeLe where
  antisymm h1 h2 :=
    ⟨fun β l => (BiEntails.to_eq ⟨h1.own β l, h2.own β l⟩),
      fun v => (BiEntails.to_eq ⟨h1.value v, h2.value v⟩)⟩

@[li_instance] instance (priority := 1001 - 0) type_le_preorder : Std.Refl (TypeLe (GF := GF)) := ⟨type_le_refl⟩
instance type_le_preorder_trans : Trans (TypeLe (GF := GF)) TypeLe TypeLe := ⟨type_le_trans⟩

theorem type_equivalence : Equivalence (TypeEquiv (GF := GF)) :=
  ⟨type_equiv_refl, type_equiv_symm, type_equiv_trans⟩
theorem type_le_of_equiv {a b : RefinedType GF} (h : TypeEquiv a b) : TypeLe a b :=
  ⟨fun β l => (BiEntails.of_eq (h.own β l)).mp, fun v => (BiEntails.of_eq (h.value v)).mp⟩

/-! stdpp's two `Proper` instances over `Forall2` (`list_relations.v:1745`, `1747`: `Proper (R ==> Forall2 R ==> Forall2 R)
(::)`, `Proper (Forall2 R ==> Forall2 R ==> Forall2 R) (++)`), which upstream's `solve_type_proper` finds through
`f_equiv'` on a struct typedef's field list (`struct_le`'s premise `Forall2 (⊑) xs ys` on literal lists) — carried at the
typing level as the registered theorems the arm applies (the `Forall2 [] []`
case closes by `reflexivity` through `RefinedC.Caesium.Forall2_refl`). The `++` counterpart is keyed on `HAppend.hAppend`, the head a
`l ++ k` goal carries (Lean's `++` notation; `List.append` is the instance's body, which no goal shows:
`btree`'s `array_p` fields, `(… at_type …) ++ List.replicate …`). -/
@[li_proper List.cons] theorem Forall2_cons_proper {A : Type} (R : A → A → Prop) (x y : A) (l k : List A)
    (hxy : R x y) (hlk : Forall2 R l k) : Forall2 R (x :: l) (y :: k) := List.Forall₂.cons hxy hlk
@[li_proper HAppend.hAppend] theorem Forall2_app_proper {A : Type} (R : A → A → Prop) (l1 k1 l2 k2 : List A)
    (h1 : Forall2 R l1 k1) (h2 : Forall2 R l2 k2) : Forall2 R (l1 ++ l2) (k1 ++ k2) := by
  induction h1 with
  | nil => exact h2
  | cons hxy _ ih => exact List.Forall₂.cons hxy ih

@[li_proper TypeLe] theorem ty_le_proper {a a' b b' : RefinedType GF} (ha : TypeEquiv a a') (hb : TypeEquiv b b') :
    TypeLe a b ↔ TypeLe a' b' := by
  constructor
  · intro h; exact type_le_trans (type_le_of_equiv (type_equiv_symm ha)) (type_le_trans h (type_le_of_equiv hb))
  · intro h; exact type_le_trans (type_le_of_equiv ha) (type_le_trans h (type_le_of_equiv (type_equiv_symm hb)))

@[li_proper RefinedType.ty_own] theorem ty_own_le {a b : RefinedType GF} (h : TypeLe a b) (β : OwnState) (l : loc) :
    a.ty_own β l ⊢ b.ty_own β l := h.own β l

@[li_proper RefinedType.ty_own] theorem ty_own_proper {a b : RefinedType GF} (h : TypeEquiv a b) (β : OwnState) (l : loc) :
    a.ty_own β l = b.ty_own β l := h.own β l

theorem ty_own_entails {a b : RefinedType GF} (h : TypeEquiv a b) (β : OwnState) (l : loc) :
    a.ty_own β l ⊢ b.ty_own β l := (type_le_of_equiv h).own β l

@[li_proper RefinedType.ty_own_val] theorem ty_own_val_le {a b : RefinedType GF} (h : TypeLe a b) (v : val) :
    a.ty_own_val v ⊢ b.ty_own_val v := h.value v

@[li_proper RefinedType.ty_own_val] theorem ty_own_val_proper {a b : RefinedType GF} (h : TypeEquiv a b) (v : val) :
    a.ty_own_val v = b.ty_own_val v := h.value v

private theorem list_equiv_le {xs ys : List (RefinedType GF)} (h : Forall2 TypeEquiv xs ys) :
    Forall2 TypeLe xs ys := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys h _ ih => exact .cons (a := x) (b := y) (l₁ := xs) (l₂ := ys) (type_le_of_equiv h) ih

private theorem list_equiv_symm {xs ys : List (RefinedType GF)} (h : Forall2 TypeEquiv xs ys) :
    Forall2 TypeEquiv ys xs := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys h _ ih => exact .cons (a := y) (b := x) (l₁ := ys) (l₂ := xs) (type_equiv_symm h) ih

theorem type_le_equiv_list (f : List (RefinedType GF) → RefinedType GF)
    (hf : ∀ xs ys, Forall2 TypeLe xs ys → TypeLe (f xs) (f ys))
    (xs ys : List (RefinedType GF)) (h : Forall2 TypeEquiv xs ys) : TypeEquiv (f xs) (f ys) :=
  Iris.Std.antisymm (hf xs ys (list_equiv_le h)) (hf ys xs (list_equiv_le (list_equiv_symm h)))

theorem ty_of_rty_le {A : Type} (r1 r2 : RType GF A) (h : ∀ x, TypeLe (x @@ r1) (x @@ r2)) :
    TypeLe (ty_of_rty r1) (ty_of_rty r2) := by
  constructor
  · intro β l
    dsimp only [ty_of_rty]
    iintro ⟨%x, H⟩
    iexists x
    iapply (h x).own β l $$ H
  · intro v
    dsimp only [ty_of_rty]
    iintro ⟨%x, H⟩
    iexists x
    iapply (h x).value v $$ H

theorem ty_of_rty_proper {A : Type} (r1 r2 : RType GF A) (h : ∀ x, TypeEquiv (x @@ r1) (x @@ r2)) :
    TypeEquiv (ty_of_rty r1) (ty_of_rty r2) :=
  Iris.Std.antisymm (ty_of_rty_le r1 r2 (fun x => type_le_of_equiv (h x)))
    (ty_of_rty_le r2 r1 (fun x => type_le_of_equiv (type_equiv_symm (h x))))

/-- type.v:631: `Notation TypeMono T := (Proper (pointwise_relation _ (⊑) ==> pointwise_relation _ (⊑)) T)`, the type of a
`Proper` instance; a class, so that the fixpoint lemmas' `` `{!TypeMono T} `` premises are instance-implicit as the
upstream's. Its instances are the pointwise laws (the dictionary's reading of `Proper`); where upstream's
`solve_type_proper` hint extern (the automation's) supplies one, a derivation site supplies it with `haveI`. -/
class TypeMono {A B : Type} (T : (A → RefinedType GF) → B → RefinedType GF) : Prop where
  mono : ∀ f g, (∀ x, TypeLe (f x) (g x)) → ∀ y, TypeLe (T f y) (T g y)

end RefinedC.Typing
