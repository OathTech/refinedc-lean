/* List length model in integer refinement.
 * Contract: Returns the length of the input model after adding one model element.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("xs : {List Int}")]]
[[rc::args("{xs.length} @ int<i32>")]]
[[rc::requires("{xs.length + 1 ≤ max_int i32}")]]
[[rc::returns("{(0 :: xs).length} @ int<i32>")]]
#else
[[rc::parameters("xs : {list Z}")]]
[[rc::args("{length xs} @ int<i32>")]]
[[rc::requires("{length xs + 1 ≤ max_int i32}")]]
[[rc::returns("{length (0 :: xs)} @ int<i32>")]]
#endif
int list_length(int n) { return n+1; }
