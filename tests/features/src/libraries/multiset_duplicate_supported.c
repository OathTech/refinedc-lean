#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (simp_all))")]]
#else
[[rc::tactics("all: try by rewrite multiplicity_disj_union !multiplicity_singleton_eq; simpl; lia.")]]
#endif
#ifdef REFINEDC_LEAN
//@rc::import Multiset from RefinedC.Lithium
#endif
/* Multiset multiplicity.
 * Contract: Returns two as the multiplicity of a duplicated singleton; duplicates must not collapse.
 * Reference: pinned RefinedC examples/paper_example_2_2.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Nat")]]
[[rc::returns("{Multiset.count n (({n} : gmultiset Nat) + {n})} @ int<i32>")]]
#else
[[rc::parameters("n : nat")]]
[[rc::returns("{multiplicity n ({[+ n +]} ⊎ {[+ n +]})} @ int<i32>")]]
#endif
int multiset_duplicate_supported(void) { return 2; }
