/* Copied from upstream's tutorial/t05_main.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end's
   spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — `Z.to_nat 10000` is `10000`; the
   headers list.h and talloc_internal.h beside this copy and include/latch.h are upstream's with their holes in Lean;
   the spinlock header's `rc::import spinlock_def` is written here (include/spinlock.h says why). The C and the
   annotation grammar are unchanged. */
#include <latch.h>
#include "list.h"
#include "talloc_internal.h"

//@rc::import spinlock_def from RefinedCExamples.examples.spinlock

[[rc::global("{talloc_initialized} @ latch")]]
static struct latch initialized = LATCH_INIT;

#define DATA_SIZE 10000
static unsigned char allocator_data[DATA_SIZE];

[[rc::requires("[initialized \"initialized\" ()]")]]
[[rc::requires("global allocator_state : uninit<struct_alloc_state>")]]
[[rc::requires("global allocator_data  : uninit<{Layout 10000 3}>")]]
[[rc::returns("int<i32>")]]
int main() {
    init_talloc();
    tfree(DATA_SIZE, allocator_data);
    latch_release(&initialized);

    test();
    return 0;
}

[[rc::requires("[initialized \"initialized\" ()]")]]
[[rc::returns("int<i32>")]]
int main2() {
    latch_wait(&initialized);

    test();
    return 0;
}
