/* Structure parameter distinct from refinement.
 * Contract: Reads the integer fixed by a structure parameter.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
struct
#ifdef REFINEDC_LEAN
[[rc::refined_by("_u : Unit")]]
[[rc::parameters("n : Int")]]
#else
[[rc::refined_by("_u : unit")]]
[[rc::parameters("n : Z")]]
#endif
cell {
[[rc::field("n @ int<i32>")]]
int value;
};
#ifdef REFINEDC_LEAN
[[rc::parameters("p : loc", "n : Int")]]
#else
[[rc::parameters("p : loc", "n : Z")]]
#endif
[[rc::args("p @ &own<cell<n>>")]]
[[rc::returns("n @ int<i32>")]]
[[rc::ensures("own p : cell<n>")]]
int structure_parameter(struct cell *p) { return p->value; }
