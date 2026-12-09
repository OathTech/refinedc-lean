/* GNU unused on a parameter: a diagnostic attribute, which changes nothing the model describes.
 * Contract: Returns 7 for any argument.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml (collect_rc_attrs keeps the rc namespace only).
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
#else
[[rc::parameters("n : Z")]]
#endif
[[rc::args("n @ int<i32>")]]
[[rc::returns("{7} @ int<i32>")]]
int gnu_unused([[gnu::unused]] int n) { return 7; }
