/* Union compound literal.
 * Contract: Reads the initialized member of a union compound literal.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
union cell { int x; unsigned int y; };
[[rc::returns("{3} @ int<i32>")]]
int union_literal(void) { union cell p = (union cell){.x=3}; return p.x; }
