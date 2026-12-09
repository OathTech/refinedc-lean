/* Defined unspecified function-call order.
 * Contract: Both allowed C call orders return one; calls are indeterminately sequenced, unlike unsequenced scalar updates.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ int<i32>>")]]
[[rc::requires("{n+1 ≤ max_int i32}")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : {n+1} @ int<i32>")]]
int next(int *p) { int n=*p; *p=n+1; return n; }
[[rc::returns("{1} @ int<i32>")]]
int call_order(void) { int n=0; return next(&n)+next(&n); }
