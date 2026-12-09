/* Copied from upstream's examples/malloc1.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean back-end's
   spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — Coq `nat` is `Nat`, `(…)%nat`
   drops its scope, `S n` is `n + 1`; the `rc::tactics` hole is the author's text in Lean's tactic syntax — upstream's
   hand-written `all: try by apply: has_layout_loc_trans'; solve_goal.` is the `rc::lemmas` sugar's shape and is spelled
   as the printer spells that sugar (LEAN-PRINTER.md L-lemmas: `liAllGoals (liTry (liApply L; solve_goal; liAllGoals
   done))`), the lemma the port's `has_layout_loc_trans'` (RefinedC/Caesium/loc.lean). The C and the annotation grammar
   are unchanged. */
// based on https://github.com/alastairreid/verifast-play/blob/master/src/malloc1.h
// and https://github.com/alastairreid/verifast-play/blob/master/src/malloc1.c

#include <stddef.h>
#include <stdint.h>
#include <refinedc.h>

typedef struct [[rc::typedef("freelist_t:{0 < len} @ optional<&own<...>>")]]
               [[rc::parameters("entry_size: Nat")]]
               [[rc::refined_by("len: Nat")]]
               [[rc::exists("nextlen : Nat")]]
               [[rc::constraints("{len = nextlen + 1}")]]
               [[rc::size("{ly_with_align entry_size entry_size}")]] freelist {
    [[rc::field("nextlen @ freelist_t<entry_size>")]]
    struct freelist *next;
} *freelist_t;

struct [[rc::parameters("entry_size: Nat")]]
       [[rc::refined_by("len: Nat")]]
       [[rc::exists("entries_in_chunk: Nat", "entries_in_entry_list: Nat", "chunk_p: loc")]]
       [[rc::constraints("{(layout_of struct_freelist) ⊑ ly_with_align entry_size entry_size}",
                         "{len = entries_in_chunk + entries_in_entry_list}")]] slab {

    // the ordering here is actually important since we first want to look at chunk_size as this determines entries_in_chunk and only later at chunk
    [[rc::field("{entries_in_chunk * entry_size} @ int<size_t>")]]
    size_t chunksize;

    [[rc::field("entry_size @ int<size_t>")]]
    size_t entry_size; // size of objects

    [[rc::field("chunk_p @ &own<uninit<{ly_with_align (entries_in_chunk * entry_size) entry_size}>>")]]
    unsigned char *chunk;

    [[rc::field("entries_in_entry_list @ freelist_t<entry_size>")]]
    freelist_t free; // deallocated objects
};

[[rc::parameters("p : loc", "chunk_p : loc", "n : Nat", "entry_size : Nat")]]
[[rc::args("p @ &own<uninit<struct_slab>>",
           "chunk_p @ &own<uninit<{ly_with_align (n * entry_size) entry_size}>>",
           "{n * entry_size} @ int<size_t>",
           "entry_size @ int<size_t>")]]
[[rc::requires("{(layout_of struct_freelist) ⊑ ly_with_align entry_size entry_size}")]]
[[rc::ensures("own p : slab<entry_size>")]]
void slab_init(struct slab *s, unsigned char *p, size_t chunksize, size_t entry_size)
{
    s->chunk = p;
    s->chunksize = chunksize;
    s->entry_size = entry_size;
    s->free = NULL;
}

[[rc::parameters("p : loc", "n : Nat", "entry_size : Nat")]]
[[rc::args("p @ &own<n @ slab<entry_size>>")]]
[[rc::returns("{0 < n} @ optional<&own<uninit<{ly_with_align entry_size entry_size}>>>")]]
[[rc::ensures("own p : {n - 1} @ slab<entry_size>")]]
 [[rc::tactics("liAllGoals (liTry (liApply has_layout_loc_trans'; solve_goal; liAllGoals done))")]]
void* slab_alloc(struct slab *s)
{
    struct freelist *f;
    void* r;
    if (s->free != NULL) {
        f = s->free;
        s->free = f->next;
        r = f;
        return r;
    } else {
        if (s->entry_size > s->chunksize) {
            return NULL;
        } else {
            r = s->chunk;
            s->chunk = s->chunk + s->entry_size;
            s->chunksize = s->chunksize - s->entry_size;
            return r;
        }
    }
}

[[rc::parameters("p : loc", "fp : loc", "n : Nat", "entry_size : Nat")]]
[[rc::args("p @ &own<n @ slab<entry_size>>", "fp @ &own<uninit<{ly_with_align entry_size entry_size}>>")]]
[[rc::ensures("own p : {n + 1} @ slab<entry_size>")]]
void slab_free(struct slab *s, void* x)
{
    struct freelist* f = x;

    f->next = s->free;
    s->free = f;
}
