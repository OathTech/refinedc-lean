// SPDX-License-Identifier: GPL-2.0-only
/*
 * Copyright (C) 2020 Google LLC
 * Author: Quentin Perret <qperret@google.com>
 */
/* Copied from upstream's linux/casestudies/page_alloc_find_buddy.c (RefinedC 2e89846b; this file GPL-2.0-only as its
   SPDX line says; see RefinedCExamples/linux/LICENSE.md) for the Lean back-end: the
   annotations' holes are rewritten in Lean syntax by hand — Coq `Z`/`nat` are `Int`/`Nat`, `list (Z * Z)` is `List (Int
   × Int)`, `length l` is `l.length`, `(…)%Z` drops its scope (`length pages =@{Z} …` is `(pages.length : Int) = …`, the
   `nat` operands of a `Z` comparison or shift cast as Coq's coercion casts them), `a <= b <= c` is `a ≤ b ∧ b ≤ c`,
   `Z.to_nat` is `Int.toNat`, `` `at_type` `` is the typing package's infix `at_type`; the two inlined `Definition`s are
   Lean `def`s; the `rc::tactics` holes are the author's text in Lean's tactic syntax on the port's fronts (`all:` is
   `liAllGoals`, ssreflect's `try by …` over a chain of host tactics is the host's `try` — the port's `liTry` absorbs
   the port fronts' ordinary failures alone, and a host `refine`/`apply`/`unfold` failing on a goal the item does not
   address is an implementation error to it —, `unfold … in *` is `try (unfold … at *)` (Coq's `unfold` succeeds on a
   goal without the constant, Lean's `unfold` fails with the host's error, which the port's `liTry` does not absorb: the
   host's `try` here absorbs that failure alone), `rewrite Z.shiftl_mul_pow2 //` is `liRw [Z.shiftl_eq_mul_pow _ _ (by
   liLia)]`, `etrans; [|done]` on an inequality is `liRefine Int.le_trans ?_ ‹_›`, `lia` is `liLia`, ssreflect's view
   `move => /L` is `intro h; have h := (L …).mp h`, Coq's `eapply L; solve_goal` is `apply L <;> solve_goal`, an `apply`
   of an iff lemma its `.mp` or `.mpr` direction (each tried as Coq's `apply` tries both), Coq's `Z.pow_le_mono_r` the
   port's proof tooling `Z.pow_two_le_pow_two`, `Z.mul_le_mono_nonneg_l` core's `Int.mul_le_mul_of_nonneg_left`;
   upstream's second item, `repeat match goal with | H : _ = Lt |- _ => rewrite -/(Z.lt _ _) in H end`, refolds `Z.lt`
   after Coq's `simpl` unfolded it to a comparison — the port's `<` on `Int` is never unfolded so, and the item has no
   counterpart (a Coq-specific step with no Lean counterpart: left out); the side file beside this copy is upstream's
   page_alloc_def.v of this source in Lean (`rc::import` below). The C and the annotation grammar are unchanged.
   */

// #include <asm/kvm_hyp.h>
// #include <nvhe/gfp.h>

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <limits.h>
#include <refinedc.h>

//@rc::import page_alloc_def from RefinedCExamples.linux.casestudies.page_alloc_find_buddy


typedef unsigned long long u64;
typedef signed long long s64;
typedef u64 phys_addr_t;
typedef u64 gfp_t;

#define PAGE_SIZE 4096
#define PAGE_SHIFT 12

/* SPDX-License-Identifier: GPL-2.0-only */
#ifndef __KVM_HYP_MEMORY_H
#define __KVM_HYP_MEMORY_H

/* #include <asm/page.h> */

/* #include <linux/types.h> */

#define HYP_MEMBLOCK_REGIONS 128
struct [[rc::refined_by("refcount : Int", "order : Int")]]
hyp_page {
	[[rc::field("refcount @ int<u16>")]]
	unsigned short refcount;
	[[rc::field("order @ int<u16>")]]
	unsigned short order;
};

extern s64 hyp_physvirt_offset;
// TODO: frontend seems to get confused by having both [extern u64 x]
// and [u64 x] in the same file: rc::global does not seem to work anymore
// extern u64 __hyp_vmemmap;
[[rc::parameters("vmemmap : loc")]]
[[rc::global("vmemmap @ intptr<u64>")]]
u64 __hyp_vmemmap;
#define hyp_vmemmap ((struct hyp_page *)__hyp_vmemmap)
/* #define hyp_vmemmap ((struct hyp_page *)__hyp_vmemmap) */

#define __hyp_pa(virt)	((phys_addr_t)(virt) + hyp_physvirt_offset)
#define __hyp_va(phys)	((void *)((phys_addr_t)(phys) - hyp_physvirt_offset))

static inline void *hyp_phys_to_virt(phys_addr_t phys)
{
	return __hyp_va(phys);
}

static inline phys_addr_t hyp_virt_to_phys(void *addr)
{
	return __hyp_pa(addr);
}

#define hyp_phys_to_pfn(phys)	((phys) >> PAGE_SHIFT)
#define hyp_pfn_to_phys(pfn)	((phys_addr_t)((pfn) << PAGE_SHIFT))
/* #define hyp_phys_to_page(phys)	(&hyp_vmemmap[hyp_phys_to_pfn(phys)]) */
#define hyp_phys_to_page(phys)	(hyp_vmemmap + hyp_phys_to_pfn(phys))
#define hyp_virt_to_page(virt)	hyp_phys_to_page(__hyp_pa(virt))
#define hyp_virt_to_pfn(virt)	hyp_phys_to_pfn(__hyp_pa(virt))

#define hyp_page_to_pfn(page)	((struct hyp_page *)(page) - hyp_vmemmap)
#define hyp_page_to_phys(page)  hyp_pfn_to_phys((hyp_page_to_pfn(page)))
#define hyp_page_to_virt(page)	__hyp_va(hyp_page_to_phys(page))
#define hyp_page_to_pool(page)	(((struct hyp_page *)page)->pool)

#endif /* __KVM_HYP_MEMORY_H */

/* SPDX-License-Identifier: GPL-2.0-only */
#ifndef __KVM_HYP_GFP_H
#define __KVM_HYP_GFP_H

/* #include <linux/list.h> */

/* #include <nvhe/memory.h> */
/* #include <nvhe/spinlock.h> */

#define HYP_MAX_ORDER	11U
//@rc::inlined def HYP_MAX_ORDER : Nat := Int.toNat 11
#define HYP_NO_ORDER	UINT_MAX
//@rc::inlined def HYP_NO_ORDER : Int := max_int u32

struct [[rc::refined_by("pages : {List (Int × Int)}",
						"npages : Nat",
						"vmemmap : loc",
						"range_start_idx : Int",
						"max_order : Int")]]
	   [[rc::exists("range_start : Int", "range_end : Int")]]
       [[rc::constraints("[initialized \"__hyp_vmemmap\" vmemmap]")]]
       [[rc::constraints("{(pages.length : Int) = range_start_idx + npages}")]]
       [[rc::constraints("{range_start = range_start_idx ≪ PAGE_SHIFT}")]]
       [[rc::constraints("{range_end = range_start + (npages : Int) ≪ PAGE_SHIFT}")]]
       [[rc::constraints("{0 ≤ range_start_idx}")]]
 hyp_pool {
	/* hyp_spinlock_t lock; */
	/* struct list_head free_area[HYP_MAX_ORDER + 1]; */
	[[rc::field("own_constrained<nonshr_constraint<{vmemmap ◁ₗ !{ array<struct_hyp_page, {pages at_type hyp_page}> } }>, range_start @ int<u64>>")]]
	phys_addr_t range_start;
	[[rc::field("range_end @ int<u64>")]]
	phys_addr_t range_end;
	[[rc::field("max_order @ int<u16>")]]
	unsigned short max_order;
};

/* GFP flags */
#define HYP_GFP_NONE	0
#define HYP_GFP_ZERO	1

/* Allocation */
void *hyp_alloc_pages(struct hyp_pool *pool, gfp_t mask, unsigned int order);
void hyp_get_page(void *addr);
void hyp_put_page(void *addr);

/* Used pages cannot be freed */
int hyp_pool_init(struct hyp_pool *pool, phys_addr_t phys,
		  unsigned int nr_pages, unsigned int used_pages);
#endif /* __KVM_HYP_GFP_H */

//u64 __hyp_vmemmap;
/* [[rc::parameters("vmemmap : loc")]] */
/* [[rc::global("&own<place<vmemmap>>")]] */
/* void *__hyp_vmemmap; */

/*
 * Example buddy-tree for a 4-pages physically contiguous pool:
 *
 *                 o : Page 3
 *                /
 *               o-o : Page 2
 *              /
 *             /   o : Page 1
 *            /   /
 *           o---o-o : Page 0
 *    Order  2   1 0
 *
 * Example of requests on this zon:
 *   __find_buddy(pool, page 0, order 0) => page 1
 *   __find_buddy(pool, page 0, order 1) => page 2
 *   __find_buddy(pool, page 1, order 0) => page 0
 *   __find_buddy(pool, page 2, order 0) => page 3
 */
[[rc::parameters("pool : loc", "pageloc : loc", "page : Int", "vmemmap : loc", "pages : {List (Int × Int)}", "npages : Nat", "range_start_idx : Int", "order : Int", "max_order : Int")]]
[[rc::args("pool @ &own<{(pages, npages, vmemmap, range_start_idx, max_order)} @ hyp_pool>",
		   "pageloc @ &own<array_ptr<struct_hyp_page, vmemmap, page, {pages.length}>>", "order @ int<u32>")]]
[[rc::requires("{0 ≤ page ≪ 12 ∧ page ≪ 12 ≤ max_int ptrdiff_t}", "{0 < pages.length}", "{0 ≤ order ∧ order ≤ HYP_MAX_ORDER}")]]
[[rc::returns("{range_start_idx ≤ find_buddy vmemmap order page ∧ find_buddy vmemmap order page < range_start_idx + npages} @ optional<&own<array_ptr<struct_hyp_page, vmemmap, {find_buddy vmemmap order page}, {pages.length}>>, null>")]]
[[rc::ensures("own pool : {(pages, npages, vmemmap, range_start_idx, max_order)} @ hyp_pool")]]
[[rc::ensures("own pageloc : array_ptr<struct_hyp_page, vmemmap, page, {pages.length}>")]]
[[rc::tactics("liAllGoals (try (unfold find_buddy PAGE_SHIFT PAGE_SIZE at *))")]]
[[rc::tactics("liAllGoals (try (liRefine Int.le_trans ?_ ‹_›; liRw [Z.shiftl_eq_mul_pow _ _ (by liLia)]; liLia))")]]
[[rc::tactics("liAllGoals (try (liRw [Z.shiftl_eq_mul_pow _ _ (by liLia)]; liRefine Int.le_trans (Int.mul_le_mul_of_nonneg_left (Z.pow_two_le_pow_two (by liLia) (by liLia)) (by liLia)) ?_))")]]
[[rc::tactics("liAllGoals (try (intro h; have h := (find_buddy_result_eq _ _ _ _ (by solve_goal)).mp h; solve_goal))")]]
[[rc::tactics("liAllGoals (try (apply (find_buddy_result' page range_start_idx order npages) <;> solve_goal))")]]
[[rc::tactics("liAllGoals (try (apply (find_buddy_result_eq _ _ _ _ (by solve_goal)).mpr <;> solve_goal))")]]
[[rc::tactics("liAllGoals (try (apply (find_buddy_result_eq _ _ _ _ (by solve_goal)).mp <;> solve_goal))")]]
static struct hyp_page *__find_buddy(struct hyp_pool *pool, struct hyp_page *p,
				     unsigned int order)
{
	rc_unfold(pool->range_start);
	phys_addr_t addr = hyp_page_to_phys(p);

	addr ^= (PAGE_SIZE << order);
	if (addr < pool->range_start || addr >= pool->range_end)
		return NULL;

	return hyp_phys_to_page(addr);
}
