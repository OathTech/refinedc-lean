/* renamed support.
 * Contract: Preserves the integer and establishes the side module proposition through its named lemma.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
//@rc::import renamed_support_support from feature_suite.src.extensions.renamed_support
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("{marked n}")]]
[[rc::lemmas("mark_any")]]
int renamed_support(int n) { return n; }
