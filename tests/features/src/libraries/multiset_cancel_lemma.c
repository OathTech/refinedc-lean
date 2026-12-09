#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (simpa only [Multiset.sub_singleton] using (Multiset.add_sub_cancel_right (s := m) (t := {n}))))")]]
#else
[[rc::tactics("all: try multiset_solver.")]]
#endif
#ifdef REFINEDC_LEAN
//@rc::import Multiset from RefinedC.Lithium
#endif
/* Multiset cancellation obligation.
 * Contract: Preserves the integer and proves cancellation of an added element in the ghost model.
 * Reference: pinned RefinedC examples/paper_example_2_2.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int", "m : {gmultiset Int}")]]
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{(m + {n}) - {n} = m}")]]
#else
[[rc::parameters("n : Z", "m : {gmultiset Z}")]]
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{(m ⊎ {[+ n +]}) ∖ {[+ n +]} = m}")]]
#endif
int multiset_cancel_lemma(int n) { return n; }
