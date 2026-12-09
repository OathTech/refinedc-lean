/* Copied from upstream's examples/wrapping_add.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — `Z` is `Int`, Coq's ``
   `mod` `` is the port's `Z.modulo` (the dictionary's counterpart, `Int.fmod`); the two side files beside this copy are
   upstream's wrapping_def.v (the macro, imported for code) and wrapping_rules.v (its typing rule, the
   consumer-registered local extension rule) in Lean. The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <refinedc.h>

#define WRAPPING_ADD(it1, it2, a, b) RC_MACRO(WrappingAdd, (a) + (b), \
     RC_MACRO_ARG(it1), RC_MACRO_ARG(it2), RC_MACRO_EXPR(a), RC_MACRO_EXPR(b))

//@rc::import wrapping_def from RefinedCExamples.examples.wrapping_add (for code only)
//@rc::import wrapping_rules from RefinedCExamples.examples.wrapping_add

[[rc::parameters("a : Int", "b : Int", "c : Int")]]
[[rc::args("a @ int<size_t>", "b @ int<size_t>", "c @ int<size_t>")]]
[[rc::requires("{(b + c < int_modulus size_t)}")]]
/* We don't want to add the following: [[rc::requires("{(a + b < int_modulus size_t)}")]] */
[[rc::returns("{Z.modulo (a + (b + c)) (int_modulus size_t)} @ int<size_t>")]]
size_t wrapping_add(size_t a, size_t b, size_t c) {
  return WRAPPING_ADD(size_t, size_t, a, (b + c));
}
