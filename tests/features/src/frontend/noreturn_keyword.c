/* _Noreturn on a function that returns.
 * Contract: Returns 7; returning from a _Noreturn function is undefined in C.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml (the function declaration's noreturn flag is not read).
 */
[[rc::returns("{7} @ int<i32>")]]
_Noreturn int noreturn_keyword(void) { return 7; }
