/* Copied from upstream's tutorial/t06_struct.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat` is `Nat`,
   `nat * nat * nat` is `Nat × Nat × Nat`, `(…)%nat` is a type ascription, and the tuple projections follow Lean's
   right-nested products (`c.1.2` is `c.2.1`, `c.2` is `c.2.2`, `(c.1, b)` is `(c.1, c.2.1, b)`) — the C and the
   annotation grammar are unchanged. */
#include <stdint.h>

struct [[rc::refined_by("r : Nat", "g : Nat", "b : Nat")]] color {
  [[rc::field("r @ int<u8>")]]
  uint8_t r;

  [[rc::field("g @ int<u8>")]]
  uint8_t g;

  [[rc::field("b @ int<u8>")]]
  uint8_t b;
};

[[rc::parameters("r : Nat", "g : Nat", "b : Nat")]]
[[rc::args("r @ int<u8>", "g @ int<u8>","b @ int<u8>")]]
[[rc::returns("{(r, g, b)} @ color")]]
struct color rgb(uint8_t r, uint8_t g, uint8_t b) {
  return (struct color){ .r = r, .g = g, .b = b };
}

[[rc::parameters("r : Nat")]]
[[rc::args("r @ int<u8>")]]
[[rc::returns("{((r, 0, 0) : Nat × Nat × Nat)} @ color")]]
struct color red(uint8_t r) {
  struct color c = { .r = r };
  return c;
}

[[rc::parameters("g : Nat")]]
[[rc::args("g @ int<u8>")]]
[[rc::returns("{((0, g, 0) : Nat × Nat × Nat)} @ color")]]
struct color green(uint8_t g) {
  return (struct color) { .g = g };
}

[[rc::parameters("b : Nat")]]
[[rc::args("b @ int<u8>")]]
[[rc::returns("{((0, 0, b) : Nat × Nat × Nat)} @ color")]]
struct color blue(uint8_t b) {
  struct color c;
  c = (struct color){ .b = b };
  return c;
}

[[rc::parameters("r : Nat", "g : Nat", "b : Nat")]]
[[rc::args("{(r, g, b)} @ color")]]
[[rc::returns("{b} @ int<u8>")]]
uint8_t getblue(struct color b) {
  return b.b;
}

[[rc::parameters("p : loc", "c : {Nat × Nat × Nat}", "r : Nat")]]
[[rc::args("p @ &own<c @ color>", "r @ int<u8>")]]
[[rc::ensures("own p : {(r, c.2.1, c.2.2)} @ color")]]
void set_red(struct color *c, uint8_t r){
  (*c).r = r;
}

[[rc::parameters("p : loc", "c : {Nat × Nat × Nat}", "g : Nat")]]
[[rc::args("p @ &own<c @ color>", "g @ int<u8>")]]
[[rc::ensures("own p : {(c.1, g, c.2.2)} @ color")]]
void set_green(struct color *c, uint8_t g){
  (*c).g = g;
}

[[rc::parameters("p : loc", "c : {Nat × Nat × Nat}", "b : Nat")]]
[[rc::args("p @ &own<c @ color>", "b @ int<u8>")]]
[[rc::ensures("own p : {(c.1, c.2.1, b)} @ color")]]
void set_blue(struct color *c, uint8_t b){
  (*c).b = b;
}

[[rc::ensures("True")]]
void argtest() {
  assert(getblue(blue(5)) == (uint8_t)5);
}
