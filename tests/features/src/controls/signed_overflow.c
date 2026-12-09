/* Undefined-behavior rejection control.
 * Contract: Deliberately unsafe; rejection is required and does not indicate missing support.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
[[rc::returns("int<i32>")]]
int signed_overflow(void) { return 2147483647 + 1; }
