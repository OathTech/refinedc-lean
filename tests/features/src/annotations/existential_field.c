/* Structure existential and constraint.
 * Contract: Reads a positive_cell existential field and returns the same positive_cell structure.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
struct
#ifdef REFINEDC_LEAN
[[rc::refined_by("_u : Unit")]]
[[rc::exists("n : Int")]]
#else
[[rc::refined_by("_u : unit")]]
[[rc::exists("n : Z")]]
#endif
[[rc::constraints("{0 < n}")]]
positive_cell {
[[rc::field("n @ int<i32>")]]
int value;
};
[[rc::parameters("p : loc")]]
[[rc::args("p @ &own<positive_cell>")]]
#ifdef REFINEDC_LEAN
[[rc::exists("r : Int")]]
#else
[[rc::exists("r : Z")]]
#endif
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("{0 < r}", "own p : positive_cell")]]
int existential_field(struct positive_cell *p) { return p->value; }
