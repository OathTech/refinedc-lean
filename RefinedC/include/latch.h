#ifndef LATCH_H
#define LATCH_H
/* Copied from upstream's examples/include/latch.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end: the annotations' holes are rewritten in Lean syntax by hand — `iProp Σ` is `IProp GF`, `□ P` is written
   under `iprop(…)`, `own_state` is the typing package's `OwnState`. The C and the annotation grammar are unchanged. */

#include <stddef.h>
#include <stdbool.h>
#include <stdatomic.h>

struct [[rc::refined_by("P : {IProp GF}")]] latch {
    [[rc::field("atomic_bool<u8, {iprop(□ P)}, True>")]]
    atomic_bool released;
};

#define LATCH_INIT ((struct latch){.released = false})

[[rc::parameters("p : loc", "beta : OwnState", "P : {IProp GF}")]]
[[rc::args("p @ &frac<beta, P @ latch>")]]
[[rc::ensures("frac beta p : P @ latch", "[P]")]]
void latch_wait(struct latch* latch);

[[rc::parameters("p : loc", "beta : OwnState", "P : {IProp GF}")]]
[[rc::args("p @ &frac<beta, P @ latch>")]]
[[rc::requires("[iprop(□ P)]")]]
[[rc::ensures("frac beta p : P @ latch")]]
void latch_release(struct latch* latch);

#endif
