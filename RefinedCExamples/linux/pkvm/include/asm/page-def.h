/* SPDX-License-Identifier: GPL-2.0-only */
/*
 * Based on arch/arm/include/asm/page.h
 *
 * Copyright (C) 1995-2003 Russell King
 * Copyright (C) 2017 ARM Ltd.
 */
/* Copied from upstream's linux/pkvm/include/asm/page-def.h (RefinedC 2e89846b; this file GPL-2.0-only as its SPDX
   line says) for the Lean back-end: the inlined prelude is rewritten in Lean by hand — Coq's `Notation X := (n)` is
   Lean's `notation "X" => n` (a numeral, typed by its use), `Z.to_nat` is `Int.toNat`. The C is unchanged.
   */
#ifndef __ASM_PAGE_DEF_H
#define __ASM_PAGE_DEF_H

#define PAGE_SHIFT 12
#define PAGE_SIZE  4096
#define PAGE_MASK  (~(PAGE_SIZE-1))

//@rc::inlined_prelude
//@notation "PAGE_SHIFT" => 12
//@notation "PAGE_SIZE" => 4096
//@
//@def PAGES (n : Nat) : layout :=
//@  ly_with_align (n * Int.toNat PAGE_SIZE) (Int.toNat PAGE_SIZE)
//@
//@notation "PAGE" => PAGES 1
//@rc::end

#endif /* __ASM_PAGE_DEF_H */
