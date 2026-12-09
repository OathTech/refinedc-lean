/* unfold order.
 * Contract: Reads the record refinement and preserves the same location and record.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
struct [[rc::refined_by("n : Int")]]
#else
struct [[rc::refined_by("n : Z")]]
#endif
[[rc::unfold_order("90")]]
cell {
[[rc::field("n @ int<i32>")]]
int value;
};
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ cell>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : n @ cell")]]
int unfold_order(struct cell *p) { return p->value; }
