/* Isolated from linux/casestudies/pgtable.c (RefinedC, BSD).
 * Keeps the upstream contract and existing ported mathematical proof route. The Lean annotations leave out
 * upstream's lemma bf_mask_cons_singleton_nonempty, which changes no goal of the port's proof, as the corpus copy of
 * pgtable.c does.
 */
#include <stdint.h>
#include <refinedc.h>
typedef uint64_t u64;
#define __bf_shf(x) (__builtin_ffsll(x) - 1)
#ifdef REFINEDC_LEAN
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
[[rc::parameters("a : Int", "k : Int", "v : Int")]]
[[rc::args("{bf_mask_cons a k bf_nil} @ bitfield_raw<u64>", "v @ int<u64>")]]
[[rc::requires("{0 ≤ a}", "{0 < k}", "{a + k ≤ 64}", "{0 ≤ v ∧ v < Z.pow 2 k}")]]
[[rc::returns("{bf_cons a k v bf_nil} @ bitfield_raw<u64>")]]
[[rc::tactics("liAllGoals (have ⟨_, _⟩ : v ≤ v ≪ a ∧ v ≪ a ≤ Z.pow 2 64 - 1 := by apply (Z_shl_bound k _ _ _) <;> solve_goal)")]]
[[rc::tactics("liAllGoals (liTry ((have hmax : max_int u64 = Z.pow 2 64 - 1 := by solve_goal); liRw [hmax]))")]]
[[rc::tactics("liAllGoals (liTry (liRw [Int.add_sub_cancel, Z_least_significant_one_nonempty_mask] <;> liTry (liRw [bf_slice_shl])))")]]
[[rc::tactics("liAllGoals (liTry solve_goal)")]]
#else
[[rc::parameters("a : Z", "k : Z", "v : Z")]]
[[rc::args("{bf_mask_cons a k bf_nil} @ bitfield_raw<u64>", "v @ int<u64>")]]
[[rc::requires("{0 ≤ a}", "{0 < k}", "{a + k ≤ 64}", "{0 ≤ v < 2^k}")]]
[[rc::returns("{bf_cons a k v bf_nil} @ bitfield_raw<u64>")]]
[[rc::tactics("all: have [??] : v ≤ v ≪ a ≤ 2^64 - 1 by apply (Z_shl_bound k _ _ _); solve_goal.")]]
[[rc::tactics("all: try have -> : max_int u64 = 2^64 - 1 by solve_goal.")]]
[[rc::tactics("all: try rewrite Z.add_simpl_r Z_least_significant_one_nonempty_mask ?bf_slice_shl.")]]
[[rc::tactics("all: try solve_goal.")]]
[[rc::lemmas("bf_mask_cons_singleton_nonempty")]]
#endif
u64 symbolic_field_prep(u64 _mask, u64 _val)
{
    return ((_val) << __bf_shf(_mask)) & (_mask);
}
