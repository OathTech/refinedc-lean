/* Explicit abstract model context.
 * Contract: Preserves the same owned location carrying an arbitrary model-indexed type.
 * Reference: pinned RefinedC examples/tests.c.
 */
[[rc::context("A : Type")]]
#ifdef REFINEDC_LEAN
[[rc::parameters("ty : {A → RefinedType GF}", "a : A", "p : loc")]]
#else
[[rc::parameters("ty : {A → type}", "a : A", "p : loc")]]
#endif
[[rc::args("p @ &own<{ty a}>")]]
[[rc::ensures("own p : {ty a}")]]
void type_parameter(void *p) {}
