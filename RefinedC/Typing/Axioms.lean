/-!
FOLLOWED: RefinedC 2e89846b, typing/axioms.v (BSD).
Coq supplies eq_rect_eq as an assumption to EqdepTheory. Lean's proof
irrelevance makes transport along a self-equality definitionally the identity;
the corresponding fact is proved here, not postulated.
-/

namespace RefinedC.Typing
universe u v

theorem eq_rect_eq {U : Sort u} (p : U) (Q : U → Sort v) (x : Q p) (h : p = p) :
    x = Eq.rec (motive := fun q _ => Q q) x h := rfl

end RefinedC.Typing
