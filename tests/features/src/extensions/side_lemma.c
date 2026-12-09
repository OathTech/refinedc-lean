/* side lemma.
 * Contract: Preserves the integer and establishes the side module proposition through its named lemma.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
//@rc::import side_lemma_support from feature_suite.src.extensions.side_lemma
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{marked n}")]]
[[rc::lemmas("mark_any")]]
int side_lemma(int n) { return n; }
