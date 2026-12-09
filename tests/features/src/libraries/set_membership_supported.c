#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (set_solver))")]]
#else
[[rc::tactics("all: try set_solver.")]]
#endif
/* Finite-set union membership.
 * Contract: Returns true with a model membership fact introduced by singleton union.
 * Reference: pinned RefinedC tutorial/t11_tree_set.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("s : {gset Int}", "n : Int")]]
[[rc::returns("{decide (n ∈ s ∪ {n})} @ builtin_boolean")]]
#else
[[rc::parameters("s : {gset Z}", "n : Z")]]
[[rc::returns("{bool_decide (n ∈ s ∪ {[n]})} @ builtin_boolean")]]
#endif
_Bool set_membership_supported(void) { return 1; }
