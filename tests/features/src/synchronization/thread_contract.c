/* External thread-launch contract.
 * Contract: Transfers the callback resource and owned argument under an external launch contract; does not verify spawning.
 * Reference: pinned RefinedC examples/paper_example_2_1.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("ty : {RefinedType GF}", "P : {IProp GF}")]]
[[rc::args("function_ptr<{fn(∀ () : Unit; &own ty; P) → ∃ () : Unit, void; True}>", "&own<ty>")]]
#else
[[rc::parameters("ty : type", "P : {iProp Σ}")]]
[[rc::args("function_ptr<{fn(∀ () : (); &own ty; P) → ∃ () : (), void; True}>", "&own<ty>")]]
#endif
[[rc::requires("[P]")]]
void launch(void (*f)(void *), void *p);
#ifdef REFINEDC_LEAN
[[rc::parameters("ty : {RefinedType GF}", "P : {IProp GF}")]]
[[rc::args("function_ptr<{fn(∀ () : Unit; &own ty; P) → ∃ () : Unit, void; True}>", "&own<ty>")]]
#else
[[rc::parameters("ty : type", "P : {iProp Σ}")]]
[[rc::args("function_ptr<{fn(∀ () : (); &own ty; P) → ∃ () : (), void; True}>", "&own<ty>")]]
#endif
[[rc::requires("[P]")]]
void thread_contract(void (*f)(void *), void *p) { launch(f,p); }
