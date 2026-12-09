/* The consumer's side file demonstration: two functions in the shape of the tutorial's [min]
   (tutorial/t01_basic.c, RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) whose specifications name the
   consumer's own definitions from the side file t01_side_extra.lean beside this source (the [rc::import] below, as
   upstream's examples import their side files): [pick_smaller] returns [smaller a b], a definition the automation's
   solver cannot open, so its two side conditions are closed by the side lemmas [smaller_of_lt] and [smaller_of_not_lt]
   through upstream's [rc::lemmas] annotation ("all: try by apply: L; solve_goal." in the Coq back-end, the Lean
   printer's L-lemmas row in this one); [first_below] requires [below a b], a consumer definition the automation's
   branch pruning cannot see through, so its else branch is pruned only by the side file's [can_solve_hook] override
   (upstream's "Ltac can_solve_hook ::= …" from a side file), which opens the consumer's definitions before the solver.
   The annotations' holes are Lean syntax. */
#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
//@rc::import t01_side_extra from RefinedCExamples.extra.t01_side

[[rc::parameters("a : Int", "b : Int")]]
[[rc::args("a @ int<i32>", "b @ int<i32>")]]
[[rc::returns("{smaller a b} @ int<i32>")]]
[[rc::lemmas("smaller_of_lt", "smaller_of_not_lt")]]
int pick_smaller(int a, int b) {
    if (a < b) {
        return a;
    } else {
        return b;
    }
}

[[rc::parameters("a : Int", "b : Int")]]
[[rc::args("a @ int<i32>", "b @ int<i32>")]]
[[rc::requires("{below a b}")]]
[[rc::returns("{a} @ int<i32>")]]
int first_below(int a, int b) {
    if (a < b) {
        return a;
    } else {
        return b;
    }
}
