/* Isolated from linux/casestudies/pgtable.c (RefinedC, BSD).
 * Keeps the upstream contract and existing ported mathematical proof route. The Lean annotations leave out two of
 * upstream's items, which change no goal of the port's proof, as the corpus copy of pgtable.c does: the
 * `unfold normalize_bitfield_eq` tactic and the lemma bf_mask_cons_singleton_nonempty.
 */
#include <stdint.h>
#include <refinedc.h>
typedef uint64_t u64;
#define __bf_shf(x) (__builtin_ffsll(x) - 1)
#ifdef REFINEDC_LEAN
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("r : Int", "a : Int", "k : Int", "res : Int")]]
[[rc::args("{bf_mask_cons a k bf_nil} @ bitfield_raw<u64>", "r @ bitfield_raw<u64>")]]
[[rc::requires("{0 ≤ a}", "{0 < k}", "{a + k ≤ 64}")]]
[[rc::requires("{normalize_bitfield_eq (bf_slice a k r) res}")]]
[[rc::returns("res @ int<u64>")]]
[[rc::tactics("liAllGoals (liTry (liRw [Int.add_sub_cancel, Z_least_significant_one_nonempty_mask]))")]]
[[rc::tactics("liAllGoals (liTry solve_goal)")]]
[[rc::lemmas("bf_shr_singleton")]]
#else
[[rc::parameters("r : Z", "a : Z", "k : Z", "res : Z")]]
[[rc::args("{bf_mask_cons a k bf_nil} @ bitfield_raw<u64>", "r @ bitfield_raw<u64>")]]
[[rc::requires("{0 ≤ a}", "{0 < k}", "{a + k ≤ 64}")]]
[[rc::requires("{normalize_bitfield_eq (bf_slice a k r) res}")]]
[[rc::returns("res @ int<u64>")]]
[[rc::tactics("all: unfold normalize_bitfield_eq in *; subst.")]]
[[rc::tactics("all: try rewrite Z.add_simpl_r Z_least_significant_one_nonempty_mask.")]]
[[rc::tactics("all: try solve_goal.")]]
[[rc::lemmas("bf_mask_cons_singleton_nonempty", "bf_shr_singleton")]]
#endif
u64 symbolic_field_get(u64 _mask, u64 _reg)
{
    return (((_reg) & (_mask)) >> __bf_shf(_mask));
}
