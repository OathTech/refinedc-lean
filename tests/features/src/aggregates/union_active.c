/* Union active member.
 * Contract: Reads the same active member after writing it.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
union cell { int x; unsigned int y; };
[[rc::returns("{3} @ int<i32>")]]
int union_active(void) { union cell p; p.x=3; return p.x; }
