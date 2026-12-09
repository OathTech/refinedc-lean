/* Protected shared field with explicit lock token.
 * Contract: Assumes the lock is held; reads an existential value and closes the resource.
 * Reference: pinned RefinedC examples/lock.c.
 */
#include <refinedc.h>
#ifdef REFINEDC_LEAN
//@rc::context [LockG GF]
[[rc::parameters("p : loc", "g : lock_id", "n : Int")]]
[[rc::exists("r : Int")]]
#else
//@rc::context `{!lockG Σ}
[[rc::parameters("p : loc", "g : lock_id", "n : Z")]]
[[rc::exists("r : Z")]]
#endif
[[rc::args("p @ &shr<tylocked_ex<g, {\"value\"}, n, λ x. x @ int<i32>>>")]]
[[rc::requires("[lock_token g []]")]]
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("[lock_token g []]", "shr p : tylocked_ex<g, {\"value\"}, n, λ x. x @ int<i32>>")]]
int locked_read(int *p) { rc_unlock(*p); return *p; }
