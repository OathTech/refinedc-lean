/* Copied from upstream's examples/mutable_map.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the annotations' holes are rewritten in Lean syntax by hand — `Z` is `Int`, `nat` is
   `Nat`, `type` is `RefinedType GF`, `gmap Z type` is the port's `gmap Int (RefinedType GF)`, `ly_size struct_item`
   keeps upstream's form (the port's coercion from `struct_layout` to `layout` is not applied by field notation), `list`
   is `List`, `length l` is `l.length`, `l !! i` is `l[i]?`, `Some`/`None` are `some`/`none`,
   `replicate`/`take`/`drop`/`filter` are `List`'s (the filter's predicate decided), `rotate` is `List.rotateLeft`,
   stdpp's `alter` is the port's `partial_alter` of the mapped function, a `{a, b, c}` tuple is `{(a, b, c)}`, `x <= y`
   is `x ≤ y`; the pure holes' arithmetic at upstream's carrier (L-zscope: the counts' and lengths' comparisons are
   `Z.le`/`Z.lt` over `Z.of_nat` in the oracle — `1 < (items.length : Int)`, `0 < (count : Int)`, `(count : Int) ≤
   count2`, `(count : Int) - 1 ≤ count2` (upstream's `Z.sub (Z.of_nat count) 1`, not `Z.of_nat (count - 1)`), `(count :
   Int) + items.length - i < count2`, `(items.length : Int) * 2 ≤ items2.length`, …; `fsm_slot_for_key`'s `(0 <
   len)%nat`, `count = length (filter …)` and the `replicate` counts at `Nat`); the `rc::tactics` holes are the author's
   ssreflect text in Lean's tactic syntax, approximations where ssreflect's combinators have no counterpart (noted in
   the note); the side file beside this copy is upstream's mutable_map_extra.v in Lean (the `rc::import` below), the
   header include/refinedc_malloc.h its Lean copy. mutable_map_addition.lean beside it is an addition: the lemma
   `fsm_slot_for_key`'s proof needs for the alignment policy A1's side condition (the quotient representable), which
   upstream's semantics lacks and the frozen `lia` counterpart cannot close for a variable divisor; the function is
   reported as stopped on an alignment side condition and closed with additions, never as upstream's. The C and the
   annotation grammar are unchanged. */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <refinedc.h>
#include <refinedc_malloc.h>

// see https://github.com/splatlab/veribetrfs/blob/master/lib/DataStructures/MutableMapImpl.i.dfy
// and https://github.com/splatlab/veribetrfs/blob/master/lib/DataStructures/MutableMapModel.i.dfy

//@rc::import mutable_map_extra from RefinedCExamples.examples.mutable_map
//@rc::import mutable_map_addition from RefinedCExamples.examples.mutable_map (for proofs only)
#define ITEM_EMPTY ((size_t)0)
#define ITEM_ENTRY ((size_t)1)
#define ITEM_TOMBSTONE ((size_t)2)

struct [[rc::tagged_union("{item_ref GF}")]]
item {
  size_t tag;

  union item_union {
    [[rc::union_tag("Empty")]]
    struct empty {
        [[rc::field("int<size_t>")]]
        size_t dummy; // TODO should empty struct be allowed / supported?
    } empty;

    [[rc::union_tag("Entry (key : Int) (ty : {RefinedType GF})")]]
    struct entry {
        [[rc::field("key @ int<size_t>")]]
        size_t key;
        [[rc::field("&own<ty>")]]
        void* value;
    } entry;

    [[rc::union_tag("Tombstone (key : Int)")]]
    struct tombstone {
        [[rc::field("key @ int<size_t>")]]
        size_t key;
    } tombstone;
  } u;
};

struct [[rc::refined_by("mp : {gmap Int (RefinedType GF)}", "items : {List (item_ref GF)}", "count : Nat")]]
       [[rc::constraints("{1 < (items.length : Int)}", "{count = (items.filter (fun x => decide (x = item_ref.Empty))).length}",
                         "{0 < (count : Int)}", "{fsm_invariant mp items}")]]
fixed_size_map {
  [[rc::field("&own<malloced<{ly_size struct_item * items.length}, array<struct_item, {items at_type item}>>>")]]
  struct item (* items)[];

  [[rc::field("count @ int<size_t>")]]
  size_t count;

  [[rc::field("{items.length} @ int<size_t>")]]
  size_t length;
};

[[rc::parameters("m : loc", "items : {List (item_ref GF)}", "count : Nat", "mp : {gmap Int (RefinedType GF)}")]]
[[rc::args("m @ &own<{mp, items, count} @ fixed_size_map>")]]
[[rc::exists("items2 : {List (item_ref GF)}", "count2: Nat")]]
[[rc::ensures("own m : {(mp, items2, count2)} @ fixed_size_map", "{(count : Int) ≤ count2}", "{1 < (count2 : Int)}",
              "{(items.length : Int) ≤ items2.length}")]]
void fsm_realloc_if_necessary(struct fixed_size_map *m);


[[rc::parameters("m : loc", "len : Nat")]]
[[rc::args("m @ &own<uninit<struct_fixed_size_map>>")]]
[[rc::args("len @ int<size_t>")]]
[[rc::requires("{1 < (len : Int)}", "{ly_size struct_item * len + 16 ≤ max_int size_t}")]]
[[rc::ensures("own m : {(∅, List.replicate len item_ref.Empty, len)} @ fixed_size_map")]]
 [[rc::lemmas("fsm_invariant_init")]]
 [[rc::tactics(
   "liAllGoals (liTry (liApply list_subequiv_split; solve_goal; liAllGoals done))")]]
 [[rc::tactics(
   "liAllGoals (liTry (liRw [length_filter_replicate_True] <;> solve_goal <;> done))")]]
 [[rc::tactics("liAllGoals (liTry (liRw [show len - i = 0 by liOmega, List.replicate_zero] <;> solve_goal <;> done))")]]
void fsm_init(struct fixed_size_map *m, size_t len) {
  size_t i;
  void *storage = xmalloc(sizeof(struct item) * len);
  m->length = len;
  m->items = storage;
  m->count = len;

  [[rc::exists("i : Nat")]]
  [[rc::inv_vars("i : i @ int<size_t>")]]
  [[rc::inv_vars("m : m @ &own<struct<struct_fixed_size_map, &own<malloced<{ly_size struct_item * len}, array<struct_item," \
                "{(List.replicate i item_ref.Empty at_type item) ++ List.replicate (len - i) (uninit struct_item)}>>>," \
                 "len @ int<size_t>, len @ int<size_t>>>")]]
  [[rc::constraints("{(i : Int) ≤ len}")]]
  for(i = 0; i < len; i += 1) {
    (*m->items)[i].tag = ITEM_EMPTY;
    (*m->items)[i].u.empty.dummy = 0;
  }
}

[[rc::parameters("len : Nat", "key : Int")]]
[[rc::args("len @ int<size_t>")]]
[[rc::args("key @ int<size_t>")]]
[[rc::requires("{0 < len}")]]
[[rc::returns("{slot_for_key_ref key len} @ int<size_t>")]]
 [[rc::lemmas("slot_for_key_ref_unfold_rem", "alignment_quot_upper")]]
size_t fsm_slot_for_key(size_t len, size_t key) {
    // TODO: hash
    return key % len;
}

[[rc::parameters("m : loc", "mp : {gmap Int (RefinedType GF)}", "items : {List (item_ref GF)}", "key : Int", "count : Nat")]]
[[rc::args("m @ &own<{(mp, items, count)} @ fixed_size_map>", "key @ int<size_t>")]]
[[rc::exists("n : Nat")]]
[[rc::returns("n @ int<size_t>")]]
[[rc::ensures("own m : {(mp, items, count)} @ fixed_size_map")]]
[[rc::ensures("{∃ x, items[n]? = some x ∧ probe_ref key items = some (n, x)}")]]
 [[rc::lemmas("lookup_lt_is_Some_2")]]
 [[rc::tactics(// FIXME: a stand-in — the port lacks `probe_ref_take_Some` (the side file's NOT PORTED list); this hole stops at that name when reached
   "liAllGoals (liTry (liEexists <;> liSplit <;> (liTry done) <;> liApply probe_ref_take_Some <;> naive_solver <;> done))")]]
 [[rc::tactics(// FIXME: a stand-in — the port lacks `probe_ref_go_next_take` (the side file's NOT PORTED list); this hole stops at that name when reached
   "liAllGoals (liTry (liApply probe_ref_go_next_take <;> (liTry done) <;> intros <;> (liTry liOmega) <;> solve_goal <;> done))")]]
size_t fsm_probe(struct fixed_size_map *m, size_t key) {
    size_t slot_idx = fsm_slot_for_key(m->length, key);

    [[rc::exists("offset : Nat")]]
    [[rc::inv_vars("slot_idx : {rotate_nat_add (slot_for_key_ref key items.length) offset items.length} @ int<size_t>")]]
    [[rc::constraints("{probe_ref_go key ((items.rotateLeft (slot_for_key_ref key items.length)).take offset) = none}")]]
    [[rc::constraints("{∃ x, items[rotate_nat_add (slot_for_key_ref key items.length) offset items.length]? = some x}")]]
    while(true) {
        if((*m->items)[slot_idx].tag == ITEM_EMPTY || ((*m->items)[slot_idx].tag == ITEM_TOMBSTONE && (*m->items)[slot_idx].u.tombstone.key == key)) {
            return slot_idx;
        }
        if((*m->items)[slot_idx].tag == ITEM_ENTRY && (*m->items)[slot_idx].u.entry.key == key) {
            return slot_idx;
        }
        rc_unfold_int(m->length);
        slot_idx = (slot_idx + 1) % m->length;
    }
}

[[rc::parameters("m : loc", "mp : {gmap Int (RefinedType GF)}", "items : {List (item_ref GF)}", "count : Nat", "key : Int", "ty : {RefinedType GF}")]]
[[rc::args("m @ &own<{(mp, items, count)} @ fixed_size_map>", "key @ int<size_t>", "&own<ty>")]]
[[rc::exists("items2 : {List (item_ref GF)}", "count2 : Nat")]]
[[rc::returns("{mp[key]?} @ optionalO<λ ty. &own<ty>>")]]
[[rc::ensures("own m : {(<[key := ty]> mp, items2, count2)} @ fixed_size_map")]]
[[rc::ensures("{(count : Int) - 1 ≤ count2}", "{(items.length : Int) ≤ items2.length}")]]
 [[rc::lemmas("fsm_invariant_insert")]]
 [[rc::tactics(
   "liAllGoals (liTry ((liRw [length_filter_insert] <;> (liTry done)); solve_goal))")]]
void *fsm_insert(struct fixed_size_map *m, size_t key, void *value) {
    fsm_realloc_if_necessary(m);
    size_t slot_idx = fsm_probe(m, key);
    void *replaced = NULL;
    struct item *item = &(*m->items)[slot_idx];
    if (item->tag == ITEM_ENTRY) {
        replaced = item->u.entry.value;
    } else if(item->tag == ITEM_EMPTY) {
      m->count -= 1;
    }

    item->tag = ITEM_ENTRY;
    item->u.entry.key = key;
    item->u.entry.value = value;

    return replaced;
}

[[rc::parameters("m : loc", "mp : {gmap Int (RefinedType GF)}", "items : {List (item_ref GF)}", "count : Nat", "key : Int")]]
[[rc::args("m @ &own<{(mp, items, count)} @ fixed_size_map>", "key @ int<size_t>")]]
[[rc::exists("p : loc", "items2 : {List (item_ref GF)}")]]
[[rc::returns("{mp[key]?} @ optionalO<λ ty. p @ &own<ty>>")]]
[[rc::ensures("own m : {(partial_alter (Option.map fun _ => place p) key mp, items2, count)} @ fixed_size_map")]]
 [[rc::tactics(
   "liAllGoals (liTry ((liRw [length_filter_insert] <;> (liTry done)); solve_goal))")]]
void *fsm_get(struct fixed_size_map *m, size_t key) {
    size_t slot_idx = fsm_probe(m, key);
    struct item *item = &(*m->items)[slot_idx];

    if (item->tag == ITEM_ENTRY) {
        return &*item->u.entry.value;
    } else {
        return NULL;
    }
}

[[rc::parameters("m : loc", "mp : {gmap Int (RefinedType GF)}", "items : {List (item_ref GF)}", "count : Nat", "key : Int")]]
[[rc::args("m @ &own<{(mp, items, count)} @ fixed_size_map>", "key @ int<size_t>")]]
[[rc::exists("items2 : {List (item_ref GF)}")]]
[[rc::returns("{mp[key]?} @ optionalO<λ ty. &own<ty>>")]]
[[rc::ensures("own m : {(delete key mp, items2, count)} @ fixed_size_map")]]
 [[rc::lemmas("fsm_invariant_delete")]]
 [[rc::tactics(
   "liAllGoals (liTry ((liRw [length_filter_insert] <;> (liTry done)); solve_goal))")]]
void *fsm_remove(struct fixed_size_map *m, size_t key) {
    void* removed;
    size_t slot_idx = fsm_probe(m, key);
    struct item *item = &(*m->items)[slot_idx];

    if (item->tag == ITEM_ENTRY) {
        removed = item->u.entry.value;
        item->tag = ITEM_TOMBSTONE;
        item->u.tombstone.key = key;
        return removed;
    } else {
        return NULL;
    }
}

[[rc::parameters("n : Int")]]
[[rc::args("n @ int<size_t>")]]
[[rc::requires("{1 < n}")]]
[[rc::exists("m : Int")]]
[[rc::returns("m @ int<size_t>")]]
[[rc::ensures("{1 < m ∧ m ≤ n}")]]
size_t compute_min_count(size_t len) {
  return 2;
}


 [[rc::tactics(// DEPARTURE: upstream's `split_and?` (stdpp tactics.v:143, `repeat split_and` over conjunctions) spelled `(liTry liConstructor)`, one `constructor` on any one-constructor goal — the port has no `split_and` front yet (Ltac 44's item (6)); respelled when it lands
   "liAllGoals (liTry (liExists items.length <;> (liTry liConstructor) <;> (liTry liRw [List.drop_of_length_le]) <;> solve_goal <;> done))")]]
 [[rc::tactics("liAllGoals (liTry (liExact ‹fsm_invariant _ _›))")]]
 [[rc::tactics(// FIXME: a stand-in — the port lacks `fsm_copy_entries_not_add` (the side file's NOT PORTED list); this hole stops at that name when reached
   "liAllGoals (liTry (liApply fsm_copy_entries_not_add; solve_goal; liAllGoals done))")]]
 [[rc::tactics(// FIXME: a stand-in — the port lacks `fsm_copy_entries_add` (the side file's NOT PORTED list); this hole stops at that name when reached
   "liAllGoals (liTry (liApply fsm_copy_entries_add; solve_goal; liAllGoals done))")]]
 [[rc::tactics(// FIXME: a stand-in — the port lacks `fsm_copy_entries_id` (the side file's NOT PORTED list); this hole stops at that name when reached
   "liAllGoals (liTry (liApply fsm_copy_entries_id; solve_goal; liAllGoals done))")]]
 [[rc::tactics(
   "liAllGoals (liTry (liApply list_subequiv_split <;> liFirst | (solve_goal; done) | (normalize_and_simpl_goal <;> (liTry solve_goal) <;> liCongr 1 <;> solve_goal <;> done)))")]]
void fsm_realloc_if_necessary(struct fixed_size_map *m) {
  if(compute_min_count(m->length) <= m->count) {
    return;
  }

  if(m->length < SIZE_MAX / 2 / sizeof(struct item) - 16) {} else { while(1); }

  struct fixed_size_map m2;
  size_t new_len = m->length * 2;

  fsm_init(&m2, new_len);
  [[rc::exists("i : Nat", "items2 : {List (item_ref GF)}", "count2 : Nat")]]
  [[rc::inv_vars("i : i @ int<size_t>")]]
  [[rc::inv_vars("m : m @ &own<struct<struct_fixed_size_map, &own<malloced<{ly_size struct_item * items.length}, array<struct_item, {List.replicate i (uninit struct_item) ++ (items.drop i at_type item)}>>>, int<size_t>, {items.length} @ int<size_t>>>")]]
  [[rc::inv_vars("m2 : {(fsm_copy_entries items i, items2, count2)} @ fixed_size_map")]]
  [[rc::constraints("{(count : Int) + items.length - i < count2}", "{(i : Int) ≤ items.length}", "{0 < (count : Int)}",
                    "{(items.length : Int) * 2 ≤ items2.length}", "{fsm_invariant mp items}",
                    "{ly_size struct_item * items.length ≤ max_int size_t}")]]
  for(size_t i = 0; i < m->length; i += 1) {
    if((*m->items)[i].tag == ITEM_ENTRY) {
      fsm_insert(&m2, (*m->items)[i].u.entry.key, (*m->items)[i].u.entry.value);
    }
    rc_unfold(m2.length);
  }
  free(m->items);
  *m = m2;
}
