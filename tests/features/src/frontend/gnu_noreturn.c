/* GNU noreturn on a function that returns.
 * Contract: Returns 7; returning from a noreturn function is undefined in GNU C.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml (collect_rc_attrs keeps the rc namespace only).
 */
[[rc::returns("{7} @ int<i32>")]]
[[gnu::noreturn]] int gnu_noreturn(void) { return 7; }
