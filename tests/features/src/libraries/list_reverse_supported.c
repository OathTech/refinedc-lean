#ifdef REFINEDC_LEAN
[[rc::tactics("liAllGoals (liTry (simp_all))")]]
#else
[[rc::tactics("all: try by rewrite length_reverse.")]]
#endif
/* List reversal support.
 * Contract: Returns a length linked to reversing the same mathematical list.
 * Reference: pinned RefinedC tutorial/t03_list.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("xs : {List Int}")]]
[[rc::args("{xs.length} @ int<i32>")]]
[[rc::returns("{xs.reverse.length} @ int<i32>")]]
#else
[[rc::parameters("xs : {list Z}")]]
[[rc::args("{length xs} @ int<i32>")]]
[[rc::returns("{length (reverse xs)} @ int<i32>")]]
#endif
int list_reverse_supported(int n) { return n; }
