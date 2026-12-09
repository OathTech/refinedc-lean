/* Tagged pointer provenance and untagging.
 * Contract: Returns the original owned address and pointee type after clearing tag bits with preserved provenance.
 * Reference: pinned RefinedC examples/tagged_ptr.c.
 */
#include <stdint.h>
#include <refinedc.h>
#ifdef REFINEDC_LEAN
[[rc::parameters("r : {loc × Int}", "ty : {RefinedType GF}")]]
#else
[[rc::parameters("r : {loc * Z}", "ty : type")]]
#endif
[[rc::args("r @ &tagged<{8}, ty>")]]
[[rc::requires("[type_alive_own ty]")]]
[[rc::returns("{r.1} @ &own<ty>")]]
void *tagged_untag(void *p) { uintptr_t n=(uintptr_t)p; return copy_alloc_id(n-n%8,p); }
