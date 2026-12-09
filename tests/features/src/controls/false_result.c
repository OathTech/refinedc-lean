/* Negative control: a false contract, not a missing feature. */
[[rc::returns("{6} @ int<i32>")]]
int false_result(void) { return 5; }
