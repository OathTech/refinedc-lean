/* Structure-local logical let.
 * Contract: Reads a field indexed through the structure-local abbreviation.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#ifdef REFINEDC_LEAN
struct [[rc::refined_by("n : Int")]]
#else
struct [[rc::refined_by("n : Z")]]
#endif
[[rc::let("twice = {n + n}")]]
cell {
[[rc::field("twice @ int<i32>")]]
int value;
};
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<n @ cell>")]]
[[rc::returns("{n+n} @ int<i32>")]]
[[rc::ensures("own p : n @ cell")]]
int let_binding(struct cell *p) { return p->value; }
