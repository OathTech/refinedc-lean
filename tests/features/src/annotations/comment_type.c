/* Comment-defined refinement type.
 * Contract: Returns the exact refinement through a comment-defined type alias.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
//@rc::typedef (n:Int) @ wrapped_int := n @ int<i32>
#else
//@rc::typedef (n:Z) @ wrapped_int := n @ int<i32>
#endif
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ wrapped_int")]]
[[rc::returns("n @ wrapped_int")]]
int comment_type(int n) { return n; }
