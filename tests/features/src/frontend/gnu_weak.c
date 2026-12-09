/* GNU weak definition.
 * Contract: Returns 7, which holds of this definition; a strong definition in another unit replaces it at link time.
 * Reference: pinned RefinedC frontend/ail_to_coq.ml (collect_rc_attrs keeps the rc namespace only).
 */
[[rc::returns("{7} @ int<i32>")]]
[[gnu::weak]] int gnu_weak(void) { return 7; }
