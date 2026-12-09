/* bitfield.
 * Contract: Returns 3 if this C form is translated faithfully.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml.
 */
struct bits { unsigned int x:2; };
[[rc::returns("{3} @ int<i32>")]]
int bitfield(void) { struct bits p={3}; return p.x; }
