/* The consumer's on-purpose stop: the tutorial's [int_id] (tutorial/t01_basic.c, RefinedC 2e89846b, BSD:
   docs/licenses/RefinedC-BSD.txt) under a specification its body cannot meet — the returned int claimed to be an owned pointer —
   so that the type system gets stuck in block "#0" and the diagnostic front [print_typesystem_goal] reports it from the
   consumer with its explicit error: the printed proof file generated_proof_int_id_stop.lean, run as printed,
   fails with that error. No module imports it. The annotations' holes are Lean syntax,
   as the Lean-annotated corpus's (corpus). */
#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>

[[rc::args("int<i32>")]]
[[rc::returns("&own<int<i32>>")]]
int int_id_stop(int a) {
    return a;
}
