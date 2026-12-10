/* Copied from upstream's examples/paper_example_2_1.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean port's
   example project (the example of the RefinedC paper's section 2.1: a bump allocator, its
   thread-safe variant over the lock of src/spinlock.c, and a fork). Coq's `nat` is `Nat`, `type`/`iProp Σ`/`gname`/`()`
   are `RefinedType GF`/`IProp GF`/`GName`/`Unit`, `Own` is `.Own`, upstream's inlined `P ? l : r` notation is written
   out as `if … then … else`, its `byte_layout` coercion is a Lean `Coe Nat layout` instance. The `rc::import
   spinlock_def` below stands in the source as the corpus copy carries it; in the upstream the line is in
   `include/spinlock.h` — `refinedc-frontend` reads a header's line as well, so either placement imports the side file. The C and the annotation grammar are upstream's; the annotations' holes are
   rewritten in Lean syntax by hand (docs/SETUP.md, "Coming from RefinedC", names the substitutions). */
// Example of Section 2.1.

#include <stddef.h>
#include <stdbool.h>
#include <refinedc.h>
#include <spinlock.h>

//@rc::import spinlock_def from ExampleProject.src.spinlock

//@rc::inlined
//@def byte_layout : Nat → layout := ly_set_size (it_layout u8)
//@instance : Coe Nat layout := ⟨byte_layout⟩
//@rc::end

struct [[rc::refined_by("a: Nat")]] mem_t {
  [[rc::field("a @ int<size_t>")]] size_t len;
  [[rc::field("&own<uninit<a>>")]] unsigned char* buffer;
};

[[rc::parameters("a: Nat", "n: Nat", "p: loc")]]
[[rc::args   ("p @ &own<a @ mem_t>", "n @ int<size_t>")]]
[[rc::returns("{n ≤ a} @ optional<&own<uninit<n>>, null>")]]
[[rc::ensures("own p : {if n ≤ a then a - n else a} @ mem_t")]]
void* alloc(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  return d->buffer + d->len;
}

// variant of alloc that allocates from the start of buffer instead of the end

[[rc::parameters("a: Nat", "n: Nat", "p: loc")]]
[[rc::args   ("p @ &own<a @ mem_t>", "n @ int<size_t>")]]
[[rc::returns("{n ≤ a} @ optional<&own<uninit<n>>, null>")]]
[[rc::ensures("own p : {if n ≤ a then a - n else a} @ mem_t")]]
void* alloc_from_start(struct mem_t* d, size_t sz) {
  if(sz > d->len) return NULL;
  d->len -= sz;
  unsigned char *res = d->buffer;
  d->buffer += sz;
  return res;
}

// Thread-safe version (given in appendix).

[[rc::parameters("lid : lock_id")]]
[[rc::global("spinlock<lid>")]]
struct spinlock lock;

[[rc::parameters("lid : lock_id")]]
[[rc::global("tylocked<lid, {\"data\"}, mem_t>")]]
struct mem_t data;

[[rc::parameters("lid : lock_id", "n : Nat")]]
[[rc::args      ("n @ int<size_t>")]]
[[rc::requires  ("[initialized \"lock\" lid]", "[initialized \"data\" lid]")]]
[[rc::returns   ("optional<&own<uninit<n>>, null>")]]
void *thread_safe_alloc(size_t size) {
  sl_lock(&lock);
  rc_unlock(data);
  void *ret = alloc(&data, size);
  sl_unlock(&lock);
  return ret;
}

// Testing thread-safety.

// RefinedC does not have forking built-in at the moment.
// We axiomatize it using the following [fork] function.

typedef void (*fork_fun)(void *);

[[rc::parameters("ty : {RefinedType GF}", "P : {IProp GF}")]]
[[rc::args("function_ptr<{fn(∀ () : Unit; &own ty; P) → ∃ () : Unit, void; True}>", "&own<ty>")]]
[[rc::requires("[P]")]]
void fork(fork_fun fn, void *arg){
  fn(arg); // Dummy implementation.
}

[[rc::args("&own<∃ n : Nat. n @ int<size_t>>")]]
[[rc::requires("[iprop(∃ lid : GName, initialized \"lock\" lid ∗ initialized \"data\" lid)]")]]
void test_thread_safe_alloc_fork_fn(void *num) {
  size_t *num_int = num;
  thread_safe_alloc(*num_int);
}

size_t param;

[[rc::parameters("lid : GName")]]
[[rc::requires("[initialized \"lock\" lid]", "[initialized \"data\" lid]")]]
[[rc::requires("[global_with_type \"param\" .Own (uninit size_t)]")]]
void test_thread_safe_alloc() {
  param = 5;
  fork(test_thread_safe_alloc_fork_fn, &param);
  thread_safe_alloc(5);
}
