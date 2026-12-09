// SPDX-License-Identifier: GPL-2.0-only
/*
 * Copyright (C) 2020 Google LLC
 * Author: Quentin Perret <qperret@google.com>
 */
/* Copied from upstream's linux/pkvm/early_alloc.c (RefinedC 2e89846b; this file GPL-2.0-only as its SPDX line says)
   for the Lean back-end's spec and proof files (upstream's own exhibit of a side-file `Hint Rewrite`): the annotations'
   holes are rewritten in Lean syntax by hand — `Z` is `Int`, `(…)%Z` drops its scope, `Z.to_nat n` is `n.toNat`, Coq's
   `≪` is the port's `≪` (`Z.shiftl`); the `rc::tactics` holes are the author's text in Lean's tactic syntax over the
   port's lemma names (`Z.shiftr_eq_div_pow`, `Z.shiftl_eq_mul_pow`) and the side file's; the side file beside this copy
   is upstream's instances.v in Lean (`rc::import` below); the header include/asm/page-def.h beside it carries the
   prelude in Lean. The C and the annotation grammar are unchanged. */
//#include <asm/kvm_pgtable.h>
//
//#include <nvhe/early_alloc.h>
//#include <nvhe/memory.h>

#include <asm/page-def.h>
#include <stddef.h>
#include <refinedc.h>
//@rc::import instances from RefinedCExamples.linux.pkvm.early_alloc (for proofs only)

//struct kvm_pgtable_mm_ops hyp_early_alloc_mm_ops;
//s64 __ro_after_init hyp_physvirt_offset;
//
//static unsigned long base;
//static unsigned long end;
//static unsigned long cur;

struct
[[rc::refined_by("base : loc", "given : Int", "remaining : Int")]]
[[rc::let("z_cur : Int = {base.2 + given * PAGE_SIZE}")]]
[[rc::let("z_end : Int = {base.2 + (given + remaining) * PAGE_SIZE}")]]
[[rc::constraints("{0 ≤ given}", "{0 ≤ remaining}", "[alloc_global base]")]]
[[rc::constraints("{base.2 + (given + remaining) * PAGE_SIZE ≤ max_int u64}")]]
region {
  [[rc::field("z_end @ int<u64>")]]
  unsigned long end;
  [[rc::field("z_cur @ int<u64>")]]
  unsigned long cur;
  [[rc::field("own_constrained<nonshr_constraint<"
                 "{(base.1, z_cur) ◁ₗ uninit (PAGES remaining.toNat)}>, "
                 "base @ intptr<u64>>")]]
  unsigned long base;
};

static struct region mem;

#define base (mem.base)
#define end (mem.end)
#define cur (mem.cur)

[[rc::parameters("p : loc", "n : Int")]]
[[rc::args("&own<place<p>>", "{0} @ int<u8>", "n @ int<u64>")]]
[[rc::requires("own p : uninit<{ly_with_align n.toNat (Int.toNat PAGE_SIZE)}>")]]
[[rc::ensures("own p : zeroed<{ly_with_align n.toNat (Int.toNat PAGE_SIZE)}>")]]
extern void memset(void *to, unsigned char c, unsigned long size);

[[rc::parameters("base : loc", "given : Int", "remaining : Int")]]
[[rc::requires("global mem : {(base, given, remaining)} @ region")]]
[[rc::returns("given @ int<size_t>")]]
[[rc::ensures("global mem : {(base, given, remaining)} @ region")]]
[[rc::tactics("liAllGoals (liRw [show ∀ a b : Int, a + b - a = b by intros; liOmega]; (liTry solve_goal))")]]
[[rc::tactics("liAllGoals (liRw [Z.shiftr_eq_div_pow _ _ (by decide)]; (liTry done); (liTry liSimp [Z.div]))")]]
unsigned long hyp_early_alloc_nr_used_pages(void)
{
  return (cur - base) >> PAGE_SHIFT;
}

[[rc::parameters("base : loc", "given : Int", "remaining : Int", "n : Int")]]
[[rc::args("n @ int<u32>")]]
[[rc::requires("global mem : {(base, given, remaining)} @ region")]]
[[rc::requires("{0 < n ∧ n ≤ remaining}", "{n ≪ PAGE_SHIFT ≤ max_int u32}")]]
[[rc::returns("&own<zeroed<PAGES<{n.toNat}>>>")]]
[[rc::ensures("global mem : {(base, given + n, remaining - n)} @ region")]]
[[rc::tactics("liAllGoals ((liTry liRw [Z.shiftl_eq_mul_pow _ _ (by decide)] at *) <;> (liTry liOmega))")]]
[[rc::tactics("liAllGoals ((liTry liRw [ly_offset_PAGES]) <;> (liTry solve_goal))")]]
void *hyp_early_alloc_contig(unsigned int nr_pages)
{
  unsigned long size = (nr_pages << PAGE_SHIFT);
  void *ret = copy_alloc_id(cur, (void*) base);

  if (!nr_pages)
    return NULL;

  if (end - cur < size)
    return NULL;

  cur += size;
  memset(ret, 0, size);

  return ret;
}

[[rc::parameters("base : loc", "given : Int", "remaining : Int")]]
[[rc::args("uninit<void*>")]]
[[rc::requires("global mem : {(base, given, remaining)} @ region")]]
[[rc::requires("{0 < remaining}")]]
[[rc::returns("&own<zeroed<PAGE>>")]]
[[rc::ensures("global mem : {(base, given + 1, remaining - 1)} @ region")]]
void *hyp_early_alloc_page(void *arg)
{
  return hyp_early_alloc_contig(1);
}

[[rc::parameters("l : loc", "n : Int", "s : Int")]]
[[rc::args("l @ &own<uninit<PAGES<{n.toNat}>>>", "s @ int<u64>")]]
[[rc::requires("{s = n * PAGE_SIZE}", "[alloc_global l]")]]
[[rc::requires("global mem : uninit<struct_region>")]]
[[rc::ensures("global mem : {(l, 0, n)} @ region")]]
void hyp_early_alloc_init(void *virt, unsigned long size)
{
  //base = cur = (unsigned long)virt;
  base = (unsigned long)virt;
  cur = base;
  end = base + size;

  //hyp_early_alloc_mm_ops.zalloc_page = hyp_early_alloc_page;
  //hyp_early_alloc_mm_ops.phys_to_virt = hyp_phys_to_virt;
  //hyp_early_alloc_mm_ops.virt_to_phys = hyp_virt_to_phys;
}
