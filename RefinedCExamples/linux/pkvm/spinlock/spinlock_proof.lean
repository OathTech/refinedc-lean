import RefinedC.Typing
import RefinedCExamples.linux.pkvm.spinlock.spinlock_def
import RefinedCExamples.linux.pkvm.spinlock.generated_code
import RefinedCExamples.linux.pkvm.spinlock.generated_spec
import RefinedCExamples.linux.pkvm.spinlock.spinlock_addition
/-!
The manual proofs the Lean-annotated `linux/pkvm/spinlock.c` names (`rc::manual_proof("RefinedCExamples.linux.pkvm.spinlock:spinlock_proof,
type_hyp_spin_lock_init")`, `type_hyp_spin_lock`, `type_hyp_spin_unlock`): upstream's
`linux/pkvm/proofs/spinlock/spinlock_proof.v` (RefinedC 2e89846b; a file of upstream's `linux/` folder, which upstream distributes under GPL-2.0: this port
carries that licence, SPDX-License-Identifier: GPL-2.0-only) in Lean
— the typing of the ticket
lock's functions by hand, each the generated script's opening, the ghost state allocated or the invariant opened between
the automation's runs, the generated tail; step for step as `examples/spinlock.c`'s `spinlock_proof.lean` ports the
upstream's `type_sl_init`, with these differences of the host: upstream's `iDestruct select (P) as …` is `irename : P => H`
by the hypothesis's statement, its `iDestruct (L with "H1 H2") as %H` on a pure conclusion `icases L $$ H1 H2 with %H`
(the hypotheses kept, as Iris keeps them), its `destruct s` the host's `cases s` with bullets (a `cases … with`
alternative is a tactic block of its own, whose shelved side conditions the final `Unshelve` does not reach), its
`repeat liRStep` the port's `liRepeat liRStep` (the host's `repeat` runs on the first goal alone), and its `iInv
"Hinv" as ">Inv"` on a `typed_read_end`/`typed_write_end` goal — which upstream's `ElimAcc` instances
`elim_acc_typed_read_end_atomic` and `elim_acc_typed_write_end_atomic` (`typing/programs.v:519`, `:591`) make possible,
instances the port does not mirror (`RefinedC/Typing/CORRESPONDENCE.md`'s rows: "not-mirrored, consulted by the theories'
proofs alone", which these manual proofs show false) — is `inv_acc` under `typed_read_end_mono_strong` /
`typed_write_end_mono_strong` with the invariant's closing wand `Hclose`, as the port's own `type_read_atomic_bool`
opens its invariant (`RefinedC/Typing/AtomicBool.lean`); upstream's `iAssert ⌜…⌝` steps over the ticket ranges are the
private lemmas below. Upstream's `Local Typeclasses Transparent …` are the port's `hint_transparent` registrations
(the `isimp only [spinlock_token] at H` / `[hyp_spinlock_t_invariant] at H` steps unfold for `icases` what Coq's
`IntoExist` finds through that transparency). The lemmas are declared in this module's
namespace, as every declaration of a side file is (L-namespace): the annotation names each by a bare `ident` and this
module, and the printed modules refer to them as `RefinedCExamples.linux.pkvm.spinlock.spinlock_proof.type_<f>`.

The side conditions upstream's tail (`Unshelve. all: … solve_goal …`) closes and the port's leaves — the bounds of
the casts `u16 → i32` and of the ticket arithmetic, shelved at the casts and unshelved at the tail (`min_int i32 ≤
owner`, `owner ≤ max_int i32`, `owner + 1 ≤ max_int u16`, `owner + 1 ≠ NO_TICKET`, …): the frozen `lia` counterpart's
preprocessing on the dictionary's `Z.pow` through `min_int`/`max_int`
— are closed by the additions file `spinlock_addition.lean`'s
`spinlock_int_bounds_addition`, called after upstream's tail (a manual proof has no annotation hook; the
call line is marked as the addition's, so the ported proof reads as upstream's plus one marked line): `type_hyp_spin_unlock` is
closed with additions, never counted as upstream's.

NOT PORTED: `type_hyp_spin_lock`
(`spinlock_proof.v:36–255`, the three loops' invariants and eight ownership branches, the CAS at the weakest-precondition
level through `wp_cas_suc_int`/`wp_cas_fail_int`, which the port has): its printed module stops at the unknown name
(`RefinedCExamples.linux.pkvm.spinlock.spinlock_proof.type_hyp_spin_lock`); the statement is stated nowhere here, so nothing is admitted.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.linux.pkvm.spinlock.generated_code RefinedCExamples.linux.pkvm.spinlock.generated_spec
open RefinedCExamples.linux.pkvm.spinlock.spinlock_def RefinedCExamples.linux.pkvm.spinlock.spinlock_addition
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.linux.pkvm.spinlock.spinlock_proof

/-! `spinlock_proof.v:11–13`: `Local Typeclasses Transparent ty_own ty_own_val with_refinement`, `hyp_spinlock_t
spinlock_token`, `frac_ptr_type frac_ptr place`. -/
hint_transparent hyp_spinlock_t : typeclass_instances
hint_transparent spinlock_token : typeclass_instances

section proofs
variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF] [LockG GF] [SpinlockG GF]

omit [TypeG GF] [GlobalG GF] [LockG GF] in
/-- upstream's `iAssert ⌜owner' = 0⌝` in `type_hyp_spin_unlock` (`spinlock_proof.v:276`): holding every ticket of
`range 0 n`, the invariant's first range is empty. -/
private theorem owner_zero_of_all_tickets (id : spinlock_def.lock_id) (owner' n : Int) (h0 : 0 ≤ owner') (hn : 0 < n) :
    ticket_range (GF := GF) id 0 n -∗ ticket_range id 0 owner' -∗ ⌜owner' = 0⌝ := by
  iintro H1 H2
  rcases Int.lt_or_eq_of_le h0 with hpos | heq
  · iexfalso
    iapply overlaping_ticket_ranges id 0 0 n owner' $$ %(⟨0, elem_of_seqZ.mpr ⟨Int.le_refl 0, by omega⟩,
      elem_of_seqZ.mpr ⟨Int.le_refl 0, by omega⟩⟩) H1 H2
  · exact pure_intro heq.symm

omit [TypeG GF] [GlobalG GF] [LockG GF] in
/-- upstream's `iAssert ⌜next'' = max_int u16⌝` (`spinlock_proof.v:289`): holding every ticket, the invariant's
second range is empty. -/
private theorem next_max_of_all_tickets (id : spinlock_def.lock_id) (n' : Int) (hle : n' ≤ max_int u16) (h0 : 0 ≤ n') :
    ticket_range (GF := GF) id 0 (max_int u16 - 1 + 1) -∗ ticket_range id n' (LAST_TICKET + 1) -∗ ⌜n' = max_int u16⌝ := by
  iintro H1 H2
  rcases Int.lt_or_eq_of_le hle with hlt | heq
  · iexfalso
    iapply overlaping_ticket_ranges id 0 n' (max_int u16 - 1 + 1) (LAST_TICKET + 1) $$ %(⟨n',
      elem_of_seqZ.mpr ⟨h0, by omega⟩, elem_of_seqZ.mpr ⟨Int.le_refl n', by simp only [LAST_TICKET]; omega⟩⟩) H1 H2
  · exact pure_intro heq

/-- upstream's `solve_ndisj` on `mtE ⊆ ⊤ ∖ ↑lockN`, as the port's `atomic_bool_mt_mask`. -/
private theorem lockN_mt_mask : mtE ⊆ (⊤ : CoPset) \ ↑spinlock_def.lockN := by
  have hd : Iris.Std.Disjoint.disjoint mtN spinlock_def.lockN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun hn => hd q ⟨hq, hn⟩⟩

omit [GlobalG GF] in
/-- `spinlock_proof.v:16–33`: `Lemma type_hyp_spin_lock_init`, its allocation strategy — `start_function
"hyp_spin_lock_init" (p) => lock`; `split_blocks ∅ []`; `iMod (alloc_lock_token_and_tickets) as (id) "(?&?&?)"`;
`repeat liRStep; liShow`; `liInst (λ x, x.1ₗ = id)`; `unfold hyp_spinlock_t_invariant`; `repeat liRStep; liShow`;
`liFromSyntax. rewrite right_id. iModIntro. iFrame.`; `by iApply ticket_range_empty`; the proof closes before upstream's side-condition tail. -/
theorem type_hyp_spin_lock_init : ⊢ typed_function (GF := GF) impl_hyp_spin_lock_init type_of_hyp_spin_lock_init := by
  start_function "hyp_spin_lock_init" (p) => lock
  split_blocks ((∅ : gmap label (IProp GF))) (([] : List Prop))
  imod alloc_lock_token_and_tickets with ⟨%id, Htok, Hrange, Hfrag⟩
  liRepeat liRStep
  liShow
  liInst (fun x => x.1ₗ = id)
  unfold hyp_spinlock_t_invariant
  liRepeat liRStep
  liShow
  liFromSyntax
  imodintro
  isplitr [Htok Hrange]
  · ihave H := ticket_range_empty id 0
    iapply H
    itrivial
  · isplitl [Htok Hrange]
    · iframe Hrange; iright; iexact Htok
    · itrivial
  Unshelve

-- maxHeartbeats 330000 for this theorem: the long script (the invariant opened four times, the tail over nine shelved side
-- conditions) closes at about 270000 heartbeats (that rung closed three times) and stops at 260000 (bisection to about
-- 5%, 2026-12-01); 330000 is 27% above the highest stop seen
set_option maxHeartbeats 330000 in
omit [GlobalG GF] in
/-- `spinlock_proof.v:258–418`: `Lemma type_hyp_spin_unlock`, preserving its ownership argument: `start_function "hyp_spin_unlock" ([[p id] s])
=> lock ticket`; `split_blocks ∅ []`; the token's witness extracted; `repeat liRStep; liShow. iIntros "!> Hinv". repeat
liRStep; liShow.`; `destruct s` — the `Own` case (the invariant's resources at hand: the agreement of the owner, the
case on the ticket or the token, the ticket put at the end of the first range, the automation to the `if`, each branch
updating the owner's counter and re-establishing the invariant) and the `Shr` case (the invariant opened to read the
owner, then once per branch to write it — and, with the last ticket, once more to reset `next` — the ticket ranges
combined, every ticket held forcing the invariant's ranges empty); the generated tail; the addition. -/
theorem type_hyp_spin_unlock : ⊢ typed_function (GF := GF) impl_hyp_spin_unlock type_of_hyp_spin_unlock := by
  start_function "hyp_spin_unlock" ([[p id] s]) => lock ticket
  split_blocks ((∅ : gmap label (IProp GF))) (([] : List Prop))
  -- Extract the real token and our ticket number (owner) with a witness.
  irename : spinlock_token _ _ => Htok0
  isimp only [spinlock_token] at Htok0
  icases Htok0 with ⟨%owner, Htok, Hauth⟩
  -- Run the automation, until we must look into the invariant.
  liRepeat liRStep
  liShow
  liFromSyntax
  iintro !> Hinv
  liRepeat liRStep
  liShow
  -- We do a different proof depending on the ownership state.
  cases s
  · -- [Own] case: we have full ownership.
    isimp only [hyp_spinlock_t_invariant] at Hinv
    icases Hinv with ⟨%owner', %next, Howner, Hnext, ⟨%h1, %h2⟩, Hfrag, Hr1, Hr2, Hcases⟩
    -- We have the token: we are the owner and our ticket is in [Hcases].
    icases owner_auth_agree _ _ _ $$ Hauth Hfrag with %heq
    subst heq
    icases Hcases with (⟨Hticket, %hlt⟩ | Htok')
    · -- We put our ticket at the end of the first ticket range.
      icases ty_own_int_in_range _ _ _ _ $$ Howner with %⟨hmin, hmax⟩
      have h0 : min_int u16 = 0 := rfl
      rw [h0] at hmin
      have hk : (0 : Int) ≤ 0 ∧ 0 ≤ owner := ⟨Int.le_refl 0, hmin⟩
      ihave Hr1' := ticket_range_insert_r (GF := GF) id 0 owner hk $$ Hr1 Hticket
      -- Run the automation up to the [if] statement.
      liRStepUntil (typed_if _ _ _ _ _)
      liRStep; liRStep; liRStep <;> liRStep <;> liShow
      · -- We have the last ticket. The next owner will be 0, we update.
        liFromSyntax
        imodintro
        imod owner_auth_update _ _ _ _ 0 $$ Hauth Hfrag with ⟨Hauth, Hfrag⟩
        -- Run the automation to the end of the function.
        liRepeat liRStep
        liShow
        -- Establish the invariant again, placing the token back inside.
        unfold hyp_spinlock_t_invariant
        liRepeat liRStep
        liShow
        liFromSyntax
        imodintro
        isplitl []
        · ihave H := ticket_range_empty id 0
          iapply H
          itrivial
        · isplitl [Hr1' Htok Hauth]
          · isplitl [Hr1']
            · iexact Hr1'
            · iright
              unfold spinlock_token
              iexists 0; iframe Htok Hauth
          · itrivial
      · -- We do not have the last ticket, we do not reset the queue.
        liFromSyntax
        imodintro
        imod owner_auth_update _ _ _ _ (owner + 1) $$ Hauth Hfrag with ⟨Hauth, Hfrag⟩
        -- Run the automation to the end of the function.
        liRepeat liRStep
        liShow
        -- Establish the invariant again, placing the token back inside.
        unfold hyp_spinlock_t_invariant
        liRepeat liRStep
        liShow
        liFromSyntax
        imodintro
        isplitl [Htok Hauth]
        · iright
          unfold spinlock_token
          iexists (owner + 1); iframe Htok Hauth
        · itrivial
    · iexfalso
      isimp only [spinlock_token] at Htok'
      icases Htok' with ⟨%_, Htok', _⟩
      iapply lock_token_exclusive _ _ _ $$ Htok Htok'
  · have h0 : min_int u16 = 0 := rfl
    -- [Shr] case: we have shared ownership, we first run the automation.
    liRepeat liRStep
    liShow
    liFromSyntax
    -- We must open the invariant to read (upstream's `iInv` on the `typed_read_end` goal, through its `ElimAcc`
    -- instance `elim_acc_typed_read_end_atomic`, is `inv_acc` under `typed_read_end_mono_strong` here, as the port's
    -- `type_read_atomic_bool` opens its invariant).
    imodintro
    unfold find_in_context
    iexists (OwnState.Shr, tytrue)
    isplitl []
    · dsimp only [FindLoc, tytrue]; itrivial
    icases Hinv with #Hinv
    iapply typed_read_end_mono_strong true ⊤ (⊤ \ ↑spinlock_def.lockN) (p at{struct_hyp_spinlock}ₗ "owner") .Shr tytrue (IntOp u16) true _ rfl
    iintro _
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨>Inv, Hclose⟩
    isimp only [hyp_spinlock_t_invariant] at Inv
    icases Inv with ⟨%owner', %next, Howner, Hnext, %hbound, Hfrag, Hrest⟩
    icases owner_auth_agree _ _ _ $$ Hauth Hfrag with %heq
    subst heq
    imodintro
    iexists OwnState.Own, (owner @@ int u16), iprop(x_1 ◁ₗ next @@ int u16 ∗ owner_frag id.γ_owner owner ∗
      (ticket_range id 0 owner ∗ ticket_range id next (LAST_TICKET + 1) ∗
        (spinlock_def.ticket id owner ∗ ⌜owner < next⌝ ∨ spinlock_token id [])))
    iframe Howner Hnext Hfrag Hrest
    iapply type_read_copy (HC := copy_as_id_inst (p at{struct_hyp_spinlock}ₗ "owner") .Own (owner @@ int u16))
    iapply (.rfl : iprop(⌜(owner @@ int (GF := GF) u16).ty_has_op_type (IntOp u16) .MCCopy⌝ ∗
      ⌜mtE ⊆ ⊤ \ ↑spinlock_def.lockN⌝ ∗ ∀ v, _) ⊢ _)
    isplit; · exact pure_intro (by rfl)
    isplit; · exact pure_intro lockN_mt_mask
    iintro %v' HP Hl Hv
    icases HP with ⟨Hnext, Hfrag, Hrest⟩
    -- close the invariant again (upstream's `iSplitL "Hnext Hrest Hl Hv H◯"`, the closing goal `iInv` left)
    imod Hclose $$ [Hl Hnext Hfrag Hrest] with -
    · iintro !>; unfold hyp_spinlock_t_invariant; iexists owner, next; iframe Hl Hnext Hfrag Hrest
      exact pure_intro hbound
    imodintro
    iexists tytrue, (owner @@ int u16)
    iframe Hv
    isplitl []
    · dsimp only [tytrue]; itrivial
    iintro _
    -- Run the automation to the write to [owner] of each branch.
    (liRepeat liRStep) <;> liShow
    · -- We have the last ticket. The next owner will be 0, we update. We must open the invariant again.
      liFromSyntax
      imodintro
      iapply typed_write_end_mono_strong true ⊤ (⊤ \ ↑spinlock_def.lockN) (IntOp u16) _ (0 @@ int u16)
        (p at{struct_hyp_spinlock}ₗ "owner") .Shr tytrue _ rfl
      iintro Hv0 _
      imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨>Inv, Hclose⟩
      isimp only [hyp_spinlock_t_invariant] at Inv
      icases Inv with ⟨%owner', %next', Howner, Hnext, ⟨%h1, %h2⟩, Hfrag, Htk1, Htk2, Hcases⟩
      -- We have the token: we are the owner and our ticket is in [Hcases].
      icases owner_auth_agree _ _ _ $$ Hauth Hfrag with %heq
      subst heq
      icases Hcases with (⟨Hticket, %hlt⟩ | Htok')
      · -- The owner will be 0, update the witness.
        imod owner_auth_update _ _ _ _ 0 $$ Hauth Hfrag with ⟨Hauth, Hfrag⟩
        -- Learn that [next'] actually is [max_int u16].
        icases ty_own_int_in_range _ _ _ _ $$ Hnext with %⟨_, hnext⟩
        have hnext' : next' = max_int u16 := by omega
        subst hnext'
        -- We perform the write and close the invariant.
        imodintro
        iexists (0 @@ int u16), OwnState.Own, ((max_int u16 - 1) @@ int u16),
          iprop(lock_token id.γ_lock [] ∗ owner_auth id.γ_owner 0 ∗ owner_frag id.γ_owner 0 ∗
            x_1 ◁ₗ max_int u16 @@ int u16 ∗ ticket_range id 0 (max_int u16 - 1) ∗
            ticket_range id (max_int u16) (LAST_TICKET + 1) ∗ spinlock_def.ticket id (max_int u16 - 1))
        iframe Hv0 Howner Htok Hauth Hfrag Hnext Htk1 Htk2 Hticket
        haveI : TCDone (((max_int u16 - 1) @@ int (GF := GF) u16).ty_has_op_type (UntypedOp (ot_layout (IntOp u16))) .MCNone) :=
          ⟨by rfl⟩
        iapply type_write_own_copy true (⊤ \ ↑spinlock_def.lockN) (0 @@ int u16) (p at{struct_hyp_spinlock}ₗ "owner")
          ((max_int u16 - 1) @@ int u16) _ (IntOp u16)
        liFromSyntaxProof
        isplit; · exact pure_intro (by rfl)
        iintro _ HP Hl
        icases HP with ⟨Htok, Hauth, Hfrag, Hnext, Htk1, Htk2, Hticket⟩
        have e : LAST_TICKET + 1 = max_int u16 := by simp only [LAST_TICKET]; omega
        -- close the invariant: the next owner is 0, the tickets are reset, the token goes back inside
        imod Hclose $$ [Hl Hnext Hfrag Htok Hauth] with -
        · iintro !>; unfold hyp_spinlock_t_invariant; iexists 0, max_int u16
          rw [e]
          iframe Hl Hnext Hfrag
          isplitl []
          · exact pure_intro ⟨by decide, by decide⟩
          isplitl []
          · ihave H := ticket_range_empty id 0
            iapply H; itrivial
          isplitl []
          · ihave H := ticket_range_empty id (max_int u16)
            iapply H; itrivial
          iright; unfold spinlock_token; iexists 0; iframe Htok Hauth
        imodintro
        iexists tytrue
        isplitl []
        · dsimp only [tytrue]; itrivial
        iintro _
        -- We have all the tickets, let's combine them.
        have hk' : (0 : Int) ≤ 0 ∧ 0 ≤ max_int u16 - 1 := ⟨Int.le_refl 0, by decide⟩
        ihave Htk := ticket_range_insert_r (GF := GF) id 0 (max_int u16 - 1) hk' $$ Htk1 Hticket
        -- Run the automation up to the write to the [next] field, open invariant.
        liRepeat liRStep
        liShow
        liFromSyntax
        imodintro
        unfold find_in_context
        iexists (OwnState.Shr, tytrue)
        isplitl []
        · dsimp only [FindLoc, tytrue]; itrivial
        iapply typed_write_end_mono_strong true ⊤ (⊤ \ ↑spinlock_def.lockN) (IntOp u16) _ (0 @@ int u16)
          (p at{struct_hyp_spinlock}ₗ "next") .Shr tytrue _ rfl
        iintro Hv0 _
        imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨>Inv, Hclose⟩
        isimp only [hyp_spinlock_t_invariant] at Inv
        icases Inv with ⟨%owner', %next'', Howner, Hnext, ⟨%h1, %h2⟩, Hfrag, Htr1, Htr2, Hcases⟩
        -- We can get [owner' = 0] since we have all the tickets.
        icases ty_own_int_in_range _ _ _ _ $$ Howner with %⟨hown, _⟩
        rw [h0] at hown
        icases owner_zero_of_all_tickets id owner' _ hown (by decide) $$ Htk Htr1 with %hown0
        subst hown0
        -- Our ticket cannot be in [Hcases], we have it already.
        icases Hcases with (⟨Hticket', _⟩ | Htok')
        · iexfalso
          iapply ticket_already_in_range id 0 (max_int u16 - 1 + 1) 0 $$ %(elem_of_seqZ.mpr ⟨Int.le_refl 0, by decide⟩) Htk Hticket'
        -- Learn that [next''] is [max_int u16].
        icases ty_own_int_in_range _ _ _ _ $$ Hnext with %⟨hnx1, hnx2⟩
        rw [h0] at hnx1
        icases next_max_of_all_tickets id next'' hnx2 hnx1 $$ Htk Htr2 with %hnx'
        subst hnx'
        -- We perform the write and close the invariant.
        imodintro
        iexists (0 @@ int u16), OwnState.Own, (max_int u16 @@ int u16),
          iprop(p at{struct_hyp_spinlock}ₗ "owner" ◁ₗ 0 @@ int u16 ∗ owner_frag id.γ_owner 0 ∗
            ticket_range id 0 (max_int u16 - 1 + 1) ∗ spinlock_token id [])
        iframe Hv0 Hnext Howner Hfrag Htk Htok'
        haveI : TCDone ((max_int u16 @@ int (GF := GF) u16).ty_has_op_type (UntypedOp (ot_layout (IntOp u16))) .MCNone) :=
          ⟨by rfl⟩
        iapply type_write_own_copy true (⊤ \ ↑spinlock_def.lockN) (0 @@ int u16) (p at{struct_hyp_spinlock}ₗ "next")
          (max_int u16 @@ int u16) _ (IntOp u16)
        liFromSyntaxProof
        isplit; · exact pure_intro (by rfl)
        iintro _ HP Hl
        icases HP with ⟨Howner, Hfrag, Htk, Htok'⟩
        imod Hclose $$ [Howner Hl Hfrag Htk Htok'] with -
        · iintro !>; unfold hyp_spinlock_t_invariant; iexists 0, 0
          iframe Howner Hl Hfrag
          isplitl []
          · exact pure_intro ⟨Int.le_refl 0, by decide⟩
          isplitl []
          · ihave H := ticket_range_empty id 0
            iapply H; itrivial
          isplitl [Htk]
          · iexact Htk
          iright; iexact Htok'
        imodintro
        iexists tytrue
        isplitl []
        · dsimp only [tytrue]; itrivial
        iintro _
        -- Run the automation to finish the branch.
        liRepeat liRStep
      · iexfalso
        isimp only [spinlock_token] at Htok'
        icases Htok' with ⟨%_, Htok', _⟩
        iapply lock_token_exclusive _ _ _ $$ Htok Htok'
    · -- We do not have the last ticket, we do not reset the queue. We must open the invariant again.
      liFromSyntax
      imodintro
      iapply typed_write_end_mono_strong true ⊤ (⊤ \ ↑spinlock_def.lockN) (IntOp u16) _ ((owner + 1) @@ int u16)
        (p at{struct_hyp_spinlock}ₗ "owner") .Shr tytrue _ rfl
      iintro Hv0 _
      imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨>Inv, Hclose⟩
      isimp only [hyp_spinlock_t_invariant] at Inv
      icases Inv with ⟨%owner', %next', Howner, Hnext, ⟨%h1, %h2⟩, Hfrag, Htk1, Htk2, Hcases⟩
      -- We have the token: we are the owner and our ticket is in [Hcases].
      icases owner_auth_agree _ _ _ $$ Hauth Hfrag with %heq
      subst heq
      icases Hcases with (⟨Hticket, %hlt⟩ | Htok')
      · -- The owner will be [owner + 1], update the witness.
        imod owner_auth_update _ _ _ _ (owner + 1) $$ Hauth Hfrag with ⟨Hauth, Hfrag⟩
        icases ty_own_int_in_range _ _ _ _ $$ Howner with %⟨hown, hownmax⟩
        rw [h0] at hown
        have hk' : (0 : Int) ≤ 0 ∧ 0 ≤ owner := ⟨Int.le_refl 0, hown⟩
        ihave Htk1' := ticket_range_insert_r (GF := GF) id 0 owner hk' $$ Htk1 Hticket
        imodintro
        iexists ((owner + 1) @@ int u16), OwnState.Own, (owner @@ int u16),
          iprop(lock_token id.γ_lock [] ∗ owner_auth id.γ_owner (owner + 1) ∗ owner_frag id.γ_owner (owner + 1) ∗
            x_1 ◁ₗ next' @@ int u16 ∗ ticket_range id 0 (owner + 1) ∗ ticket_range id next' (LAST_TICKET + 1))
        iframe Hv0 Howner Htok Hauth Hfrag Hnext Htk1' Htk2
        haveI : TCDone ((owner @@ int (GF := GF) u16).ty_has_op_type (UntypedOp (ot_layout (IntOp u16))) .MCNone) :=
          ⟨by rfl⟩
        iapply type_write_own_copy true (⊤ \ ↑spinlock_def.lockN) ((owner + 1) @@ int u16) (p at{struct_hyp_spinlock}ₗ "owner")
          (owner @@ int u16) _ (IntOp u16)
        liFromSyntaxProof
        isplit; · exact pure_intro (by rfl)
        iintro _ HP Hl
        icases HP with ⟨Htok, Hauth, Hfrag, Hnext, Htk1, Htk2⟩
        imod Hclose $$ [Hl Hnext Hfrag Htk1 Htk2 Htok Hauth] with -
        · iintro !>; unfold hyp_spinlock_t_invariant; iexists (owner + 1), next'
          iframe Hl Hnext Hfrag Htk1 Htk2
          isplitl []
          · exact pure_intro ⟨by omega, by simp only [NO_TICKET] at h2 ⊢; omega⟩
          iright; unfold spinlock_token; iexists (owner + 1); iframe Htok Hauth
        imodintro
        iexists tytrue
        isplitl []
        · dsimp only [tytrue]; itrivial
        iintro _
        -- Run the automation to finish the branch.
        liRepeat liRStep
      · iexfalso
        isimp only [spinlock_token] at Htok'
        icases Htok' with ⟨%_, Htok', _⟩
        iapply lock_token_exclusive _ _ _ $$ Htok Htok'
  -- Solving side-conditions.
  Unshelve
  all_goals unshelve_sidecond ; sidecond_hook ; prepare_sideconditions ; normalize_and_simpl_goal <;> (try solve_goal) <;> unsolved_sidecond_hook
  -- ADDITION (a ported manual proof has no
  -- annotation hook, so its additions file is called from its tail, the one marked line beyond upstream's script):
  -- `spinlock_addition.lean`'s `spinlock_int_bounds_addition` on the cast and ticket bounds the port's `lia` counterpart leaves
  all_goals spinlock_int_bounds_addition
end proofs
end RefinedCExamples.linux.pkvm.spinlock.spinlock_proof
