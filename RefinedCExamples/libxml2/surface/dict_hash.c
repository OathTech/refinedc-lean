/*
 * dict.c: dictionary of reusable strings, just used to avoid allocation
 *         and freeing operations.
 *
 * Copyright (C) 2003-2012 Daniel Veillard.
 *
 * Permission to use, copy, modify, and distribute this software for any
 * purpose with or without fee is hereby granted, provided that the above
 * copyright notice and this permission notice appear in all copies.
 *
 * THIS SOFTWARE IS PROVIDED ``AS IS'' AND WITHOUT ANY EXPRESS OR IMPLIED
 * WARRANTIES, INCLUDING, WITHOUT LIMITATION, THE IMPLIED WARRANTIES OF
 * MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE. THE AUTHORS AND
 * CONTRIBUTORS ACCEPT NO RESPONSIBILITY IN ANY CONCEIVABLE MANNER.
 *
 * Author: Daniel Veillard
 */
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
/* Native bodies from dict.c of libxml2 v2.15.4, 96498992, under the notice above. The macros HASH_ROL, HASH_ROR, HASH_INIT, HASH_UPDATE and HASH_FINISH below are from its include/private/dict.h, under libxml2's general (MIT) terms: docs/licenses/libxml2-Copyright.txt.
   The annotations are those of this project's earlier, unpublished Coq verification of libxml2 with RefinedC (at its commit c6abac5d), with their holes in Lean. Whole dict.c is refused.
   The hash functions and the generator step only; the mutex helpers and
   xmlGlobalRandom were removed and are not part of this repository. */
#include <stddef.h>
#define ATTRIBUTE_NO_SANITIZE_INTEGER
//@rc::import dict_hash_extra from RefinedCExamples.libxml2.surface.dict_hash
#define HASH_ROL31(x,n) ((x) << (n) | ((x) & 0x7FFFFFFF) >> (31 - (n)))
[[rc::parameters("a : Int", "b : Int")]]
[[rc::args("a @ int<u32>", "b @ int<u32>")]]
[[rc::returns("{dictCombineHash a b} @ int<u32>")]]
[[rc::tactics("liAllGoals (liTry (dict_combine_pure))")]]
unsigned
xmlDictCombineHash(unsigned v1, unsigned v2) {
    /*
     * The upper bit of hash values is always set, so we have to operate on
     * 31-bit hashes here.
     */
    v1 ^= v2;
    v1 += HASH_ROL31(v2, 5);

    return((v1 & 0xFFFFFFFF) | 0x80000000);
}

#define HASH_ROL(x,n) ((x) << (n) | ((x) & 0xFFFFFFFF) >> (32 - (n)))
#define HASH_ROR(x,n) (((x) & 0xFFFFFFFF) >> (n) | (x) << (32 - (n)))

[[rc::parameters("p : loc", "a : Int", "b : Int")]]
[[rc::args("p @ &own<array<u32, {[a @@ int u32, b @@ int u32]}>>")]]
[[rc::returns("{rngResult a} @ int<u32>")]]
[[rc::ensures("own p : array<u32, {[rngNext0 a b @@ int u32, rngNext1 a b @@ int u32]}>")]]
ATTRIBUTE_NO_SANITIZE_INTEGER
static unsigned
xoroshiro64ss(unsigned *s) {
    unsigned s0 = s[0];
    unsigned s1 = s[1];
    unsigned result = HASH_ROL(s0 * 0x9E3779BB, 5) * 5;

    s1 ^= s0;
    s[0] = HASH_ROL(s0, 26) ^ s1 ^ (s1 << 9);
    s[1] = HASH_ROL(s1, 13);

    return(result & 0xFFFFFFFF);
}

typedef unsigned char xmlChar;
#define MAX_HASH_SIZE (1u << 31)
/*
 * GoodOAAT: One of a smallest non-multiplicative One-At-a-Time functions
 * that passes SMHasher.
 *
 * Author: Sokolov Yura aka funny-falcon
 */

#define HASH_INIT(h1, h2, seed) \
    do { \
        h1 = seed ^ 0x3b00; \
        h2 = HASH_ROL(seed, 15); \
    } while (0)

#define HASH_UPDATE(h1, h2, ch) \
    do { \
        h1 += ch; \
        h1 += h1 << 3; \
        h2 += h1; \
        h2 = HASH_ROL(h2, 7); \
        h2 += h2 << 2; \
    } while (0)

/* Result is in h2 */
#define HASH_FINISH(h1, h2) \
    do { \
        h1 ^= h2; \
        h1 += HASH_ROL(h2, 14); \
        h2 ^= h1; h2 += HASH_ROR(h1, 6); \
        h1 ^= h2; h1 += HASH_ROL(h2, 5); \
        h2 ^= h1; h2 += HASH_ROR(h1, 8); \
        h2 &= 0xFFFFFFFF; \
    } while (0)


[[rc::parameters("seed : Int", "bytes : {List Int}", "terminated : Bool", "maxLen : Int", "p : loc")]]
[[rc::args("seed @ int<u32>", "&shr<array<u8, {(hashInput bytes terminated) at_type (int u8)}>>", "maxLen @ int<size_t>", "p @ &own<uninit<size_t>>")]]
[[rc::requires("{Forall (fun x => x ≠ 0) bytes}", "{0 ≤ maxLen}", "{terminated = true ∨ maxLen ≤ (bytes.length : Int)}")]]
[[rc::returns("{dictHashName seed bytes (maxLen.toNat)} @ int<u32>")]]
[[rc::ensures("own p : {min (bytes.length) (maxLen.toNat)} @ int<size_t>")]]
[[rc::tactics("liAllGoals (liTry (hash_name))")]]
ATTRIBUTE_NO_SANITIZE_INTEGER
static unsigned
xmlDictHashName(unsigned seed, const xmlChar* data, size_t maxLen,
                size_t *plen) {
    unsigned h1, h2;
    size_t i;

    [[rc::inv_vars("h1 : {(hashInit seed).1} @ int<u32>", "h2 : {(hashInit seed).2} @ int<u32>")]]
    HASH_INIT(h1, h2, seed);

    [[rc::exists("i : Nat")]]
    [[rc::inv_vars("i : i @ int<size_t>", "h1 : {(hashPrefix seed bytes i).1} @ int<u32>", "h2 : {(hashPrefix seed bytes i).2} @ int<u32>")]]
    [[rc::constraints("{i ≤ bytes.length}", "{(i : Int) ≤ maxLen}")]]
    for (i = 0; i < maxLen && data[i]; i++) {
        [[rc::exists("i : Nat")]]
        [[rc::inv_vars("i : i @ int<size_t>", "h1 : {(hashPrefix seed bytes (i + 1)).1} @ int<u32>", "h2 : {(hashPrefix seed bytes (i + 1)).2} @ int<u32>")]]
        [[rc::constraints("{i < bytes.length}", "{(i : Int) < maxLen}", "{maxLen ≤ max_int size_t}")]]
        HASH_UPDATE(h1, h2, data[i]);
    }

    [[rc::inv_vars("i : {min (bytes.length) (maxLen.toNat)} @ int<size_t>", "h1 : int<u32>", "h2 : {hashFinish (hashPrefix seed bytes (min (bytes.length) (maxLen.toNat)))} @ int<u32>")]]
    HASH_FINISH(h1, h2);

    *plen = i;
    return(h2 | MAX_HASH_SIZE);
}

