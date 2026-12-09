/* Variadic external call.
 * Contract: A genuine variadic call is attempted under an external function specification.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::args("{1} @ int<i32>")]]
[[rc::returns("{7} @ int<i32>")]]
int variadic(int n, ...);
[[rc::returns("{7} @ int<i32>")]]
int variadic_call(void) { return variadic(1,7); }
