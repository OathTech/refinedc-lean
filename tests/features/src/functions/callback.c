/* Caller uses callback specification.
 * Contract: Returns seven by applying the callback contract; the callback body is supplied by the caller.
 * Reference: pinned RefinedC examples/tests.c.
 */
#ifdef REFINEDC_LEAN
[[rc::args("function_ptr<{fn(∀ () : Unit; True) → ∃ () : Unit, 7 @@ int i32; True}>")]]
#else
[[rc::args("function_ptr<{fn(∀ () : (); True) → ∃ () : (), 7 @ int i32; True}>")]]
#endif
[[rc::returns("{7} @ int<i32>")]]
int callback(int (*f)(void)) { return f(); }
