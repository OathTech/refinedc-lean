import RefinedC.Typing
import RefinedCExamples.linux.pkvm.spinlock.generated_code
/-!
The side file the Lean-annotated `linux/pkvm/spinlock.c` imports (`//@rc::import spinlock_def from
RefinedCExamples.linux.pkvm.spinlock`): upstream's `linux/pkvm/proofs/spinlock/spinlock_def.v` (RefinedC
2e89846b; a file of upstream's `linux/` folder, which upstream distributes under GPL-2.0: this port
carries that licence, SPDX-License-Identifier: GPL-2.0-only) transcribed into Lean by hand
— the ticket lock's ghost state, its lemmas and the type `hyp_spinlock_t`
over this source's printed `struct_hyp_spinlock`. The dictionary's counterparts (`RefinedC/Caesium/COUNTERPART-DICTIONARY.md`): upstream's
`gmapR Z (exclR unitO)` of tickets is `DisjointLeibnizSet (gset Int)`, as the typing package's `lock_token` carries
`gmapR string (exclR unitO)` (`RefinedC/Typing/Locked.lean`'s `LockSetR`), `own γ {[i := Excl ()]}` being
`iOwn γ (.valid {i})`; upstream's `excl_authR ZO` is iris-lean's `ExclAuth.ExclAuthR (A := Int)` (`●E`/`◯E`) over the
discrete OFE on `Int` (`COFE.ofDiscrete`, as `RefinedC/Iris/ByteHeap.lean` declares `Nat`'s); `inG Σ` is `ElemG GF (constOF …)`,
`spinlockΣ`/`subG_spinlockG` as `Locked.lean`'s `lockGF`/`subG_lockG`; `seqZ` is the dictionary's; the `seal`ed
`ticket_range` is an `@[irreducible]` definition with its `ticket_range_eq` (the seal is Coq's device for the same
opacity). Upstream's record `lock_id` shadows the typing package's `lock_id` (Coq's later import wins): a printed module
names it `spinlock_def.lock_id`, through the module path's namespace. Every instance is written at upstream's cost in
the port's convention (`priority := 1001 - c`): upstream's priority-less `Global Instance` is cost 0. The lemmas are the
upstream's statements, their proofs Lean's (a proof of the identical statement is not mirrored; the `seqZ` facts the proofs
use are private tooling over core's `List.range'`). Upstream's `Global Typeclasses Opaque hyp_spinlock_t lock_token` is
the port's `hint_opaque` registration (`lock_token`'s already the typing package's, `RefinedC/Typing/Opacity.lean`).
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.Algebra Iris.BI Iris.ProofMode Iris.Std
open RefinedCExamples.linux.pkvm.spinlock.generated_code
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.linux.pkvm.spinlock.spinlock_def

/-- `spinlock_def.v:7`: `Notation range k n := (seqZ k (n - k)) (only parsing)`. -/
abbrev range (k n : Int) : List Int := seqZ k (n - k)

/-- `spinlock_def.v:9–10`: `Notation LAST_TICKET := (max_int u16 - 1)`, `Notation NO_TICKET := (max_int u16)`. -/
abbrev LAST_TICKET : Int := max_int u16 - 1
abbrev NO_TICKET : Int := max_int u16

/-- `spinlock_def.v:12`: the lock's namespace (upstream's definition beside the typing package's `lockN`). -/
def lockN : Namespace := ndot nroot "lockN"

/-- `spinlock_def.v:14–18`: the lock id, three ghost names. -/
structure lock_id where mk_lock_id ::
  γ_lock : GName
  γ_tickets : GName
  γ_owner : GName

/-- upstream's `ZO`: the discrete OFE on `Int` (`leibnizO Z`). -/
scoped instance : COFE Int := COFE.ofDiscrete _
scoped instance : OFE.Discrete Int := ⟨fun h => h⟩
/-- the dictionary's counterpart of `gmapR Z (exclR unitO)`: the disjoint-set resource over `gset Int` (as `LockSetR`). -/
abbrev TicketSetR := DisjointLeibnizSet (gset Int)
/-- upstream's `excl_authR ZO`. -/
abbrev OwnerR := ExclAuth.ExclAuthR (A := Int)

/-- `spinlock_def.v:21–24`: `Class spinlockG Σ := SpinLockG { lock_tickets_inG :: inG Σ (gmapR Z (exclR unitO));
lock_owner_inG :: inG Σ (excl_authR ZO) }`. -/
class SpinlockG (GF : BundledGFunctors) where
  lock_tickets_inG : ElemG GF (constOF TicketSetR)
  lock_owner_inG : ElemG GF (constOF OwnerR)
attribute [reducible, instance] SpinlockG.lock_tickets_inG SpinlockG.lock_owner_inG

/-- `spinlock_def.v:25–29`: `spinlockΣ` and `subG_spinlockG`, as `RefinedC/Typing/Locked.lean`'s `lockGF`/`subG_lockG`. -/
def spinlockGF : BundledGFunctors
  | 0 => ⟨constOF TicketSetR⟩
  | 1 => ⟨constOF OwnerR⟩
  | _ => ⟨constOF Unit⟩
instance spinlockGF_pre : SpinlockG spinlockGF where
  lock_tickets_inG := ⟨0, rfl⟩
  lock_owner_inG := ⟨1, rfl⟩
abbrev subG_spinlockG {GF : BundledGFunctors} [h1 : ElemG GF (constOF TicketSetR)] [h2 : ElemG GF (constOF OwnerR)] :
    SpinlockG GF := ⟨h1, h2⟩

/-! The `seqZ` facts the lemmas below use (stdpp's `elem_of_seqZ`, `NoDup_seqZ`, `seqZ_app`, `seqZ_cons`), proof tooling
over core's `List.range'`; `elem_of_seqZ` is public, the manual proofs' `apply elem_of_seqZ` steps use it. -/
theorem elem_of_seqZ {m len i : Int} : i ∈ seqZ m len ↔ m ≤ i ∧ i < m + len := by
  unfold seqZ seq
  simp only [List.mem_map, List.mem_range']
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩; omega
  · intro h; refine ⟨(i - m).toNat, ⟨(i - m).toNat, by omega, by omega⟩, by omega⟩

private theorem seqZ_nodup (m len : Int) : (seqZ m len).Nodup := by
  unfold seqZ seq
  exact List.Pairwise.map (fun i : Nat => (i : Int) + m) (fun a b (h : a ≠ b) => by omega) (List.nodup_range' ..)

private theorem seqZ_snoc {m len : Int} (h : 0 ≤ len) : seqZ m (len + 1) = seqZ m len ++ [m + len] := by
  unfold seqZ seq
  have : (len + 1).toNat = len.toNat + 1 := by omega
  rw [this, List.range'_concat, List.map_append]
  simp only [List.map_cons, List.map_nil, Nat.zero_add, Nat.one_mul]
  congr 2; omega

private theorem seqZ_cons {m len : Int} (h : 0 < len) : seqZ m len = m :: seqZ (m + 1) (len - 1) := by
  unfold seqZ seq
  have : len.toNat = (len - 1).toNat + 1 := by omega
  rw [this, List.range'_succ, List.map_cons]
  simp only [Int.ofNat_zero, Int.zero_add, List.cons.injEq, true_and]
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
  congr 1; funext i; simp only [Function.comp]; omega

/-! Upstream's one section `type` (`Context \`{!typeG Σ} \`{!lockG Σ} \`{!spinlockG Σ}`) is three here, each item under
the classes its statement uses (Lean includes every instance variable the statement's `GF` reaches and flags the unused
ones; section layering is an elaboration artefact, not mirrored). -/
section tickets
variable {GF : BundledGFunctors} [SpinlockG GF]
open Iris.ExclAuth in
/-- `spinlock_def.v:34`: `owner_auth γ i := own γ (●E i)`. -/
def owner_auth (γ : GName) (i : Int) : IProp GF := iOwn (F := constOF OwnerR) γ (●E i)
open Iris.ExclAuth in
/-- `spinlock_def.v:37`: `owner_frag γ i := own γ (◯E i)`. -/
def owner_frag (γ : GName) (i : Int) : IProp GF := iOwn (F := constOF OwnerR) γ (◯E i)

/-- `spinlock_def.v:43`: `ticket_aux γ i := own γ {[i := Excl ()]} ∗ ⌜i ≠ NO_TICKET⌝`. -/
def ticket_aux (γ : GName) (i : Int) : IProp GF :=
  iprop(iOwn (F := constOF TicketSetR) γ (.valid ({i} : gset Int)) ∗ ⌜i ≠ NO_TICKET⌝)

/-- `spinlock_def.v:46`. -/
def ticket (id : lock_id) (i : Int) : IProp GF := ticket_aux id.γ_tickets i

/-- `spinlock_def.v:49`: the tickets of `range k n`. -/
def ticket_range_def (id : lock_id) (k n : Int) : IProp GF := iprop([∗list] i ∈ range k n, ticket id i)

/-- `spinlock_def.v:52–55`: the sealed `ticket_range` (`seal`/`unseal`; here `@[irreducible]`) and its `ticket_range_eq`. -/
@[irreducible] def ticket_range (id : lock_id) (k n : Int) : IProp GF := ticket_range_def id k n
theorem ticket_range_eq : ticket_range (GF := GF) = ticket_range_def (GF := GF) := by
  unfold ticket_range; rfl

@[li_instance] instance (priority := 1001 - 0) owner_auth_timeless (γ : GName) (i : Int) : Timeless (owner_auth (GF := GF) γ i) := by
  unfold owner_auth; exact iOwn_timeless
@[li_instance] instance (priority := 1001 - 0) owner_frag_timeless (γ : GName) (i : Int) : Timeless (owner_frag (GF := GF) γ i) := by
  unfold owner_frag; exact iOwn_timeless
@[li_instance] instance (priority := 1001 - 0) ticket_aux_timeless (γ : GName) (i : Int) : Timeless (ticket_aux (GF := GF) γ i) := by
  unfold ticket_aux
  haveI : Timeless (iOwn (F := constOF TicketSetR) (GF := GF) γ (.valid ({i} : gset Int))) := iOwn_timeless
  infer_instance
@[li_instance] instance (priority := 1001 - 0) ticket_timeless (id : lock_id) (i : Int) : Timeless (ticket (GF := GF) id i) := by
  unfold ticket; infer_instance
/-- `spinlock_def.v:57`. -/
@[li_instance] instance (priority := 1001 - 0) ticket_range_timeless (id : lock_id) (k n : Int) :
    Timeless (ticket_range (GF := GF) id k n) := by
  rw [ticket_range_eq]; unfold ticket_range_def
  exact BigSepL.bigSepL_timeless (fun _ => inferInstance)

/-- `spinlock_def.v:60`. -/
theorem ticket_range_empty (id : lock_id) (n : Int) : ⊢@{IProp GF} iprop(True) ∗-∗ ticket_range id n n := by
  rw [ticket_range_eq]; unfold ticket_range_def range
  rw [Int.sub_self]
  have : seqZ n 0 = [] := by unfold seqZ seq; rfl
  rw [this, BigSepL.bigSepL_nil.to_eq]
  exact and_intro (wand_intro affine) (wand_intro (pure_intro trivial))

/-- `spinlock_def.v:67`. -/
theorem ticket_range_insert_r (id : lock_id) (k n : Int) (h : 0 ≤ k ∧ k ≤ n) :
    ticket_range (GF := GF) id k n -∗ ticket id n -∗ ticket_range id k (n + 1) := by
  rw [ticket_range_eq]; unfold ticket_range_def range
  have : n + 1 - k = (n - k) + 1 := by omega
  rw [this, seqZ_snoc (by omega), BigSepL.bigSepL_snoc.to_eq]
  have : k + (n - k) = n := by omega
  rw [this]
  iintro H1 H2; iframe H1 H2

/-- `spinlock_def.v:77`. -/
theorem split_first_ticket (id : lock_id) (k n : Int) (h : 0 ≤ k ∧ k < n) :
    ticket_range (GF := GF) id k n -∗ ticket id k ∗ ticket_range id (k + 1) n := by
  rw [ticket_range_eq]; unfold ticket_range_def range
  have : n - (k + 1) = n - k - 1 := by omega
  rw [this, seqZ_cons (by omega), BigSepL.bigSepL_cons.to_eq]
  iintro ⟨H1, H2⟩; iframe H1 H2

/-- `spinlock_def.v:91`. -/
theorem ticket_non_duplicable (id : lock_id) (i1 i2 : Int) (he : i1 = i2) :
    ticket (GF := GF) id i1 -∗ ticket id i2 -∗ iprop(False) := by
  subst he; unfold ticket ticket_aux
  iintro ⟨H1, _⟩ ⟨H2, _⟩
  ihave H := iOwn_op.mpr $$ [H1 H2]
  · iframe H1 H2
  ihave H := iOwn_cmraValid $$ H
  icases internalCmraValid_discrete (A := TicketSetR) $$ H with %hv
  exact pure_intro ((LawfulSet.disjoint_singleton_left.mp (DisjointLeibnizSet.valid_op_iff_disj.mp hv))
    (LawfulSet.mem_singleton.mpr rfl))

/-- `spinlock_def.v:100`. -/
theorem ticket_not_NO_TICKET (id : lock_id) (i : Int) : ticket (GF := GF) id i -∗ ⌜i ≠ NO_TICKET⌝ := by
  unfold ticket ticket_aux
  iintro ⟨_, %h⟩
  exact pure_intro h

/-- `spinlock_def.v:106`. -/
theorem ticket_already_in_range (id : lock_id) (k n i : Int) :
    ⌜i ∈ range k n⌝ -∗ ticket_range (GF := GF) id k n -∗ ticket id i -∗ iprop(False) := by
  rw [ticket_range_eq]; unfold ticket_range_def
  iintro %Hi Hr Ht
  ihave Ht' := BigSepL.bigSepL_mem Hi $$ Hr
  iapply ticket_non_duplicable id i i rfl $$ Ht Ht'

/-- `spinlock_def.v:114`. -/
theorem overlaping_ticket_ranges (id : lock_id) (k1 k2 n1 n2 : Int) :
    ⌜∃ i, i ∈ range k1 n1 ∧ i ∈ range k2 n2⌝ -∗ ticket_range (GF := GF) id k1 n1 -∗ ticket_range id k2 n2 -∗ iprop(False) := by
  rw [ticket_range_eq]; unfold ticket_range_def
  iintro %⟨i, hi1, hi2⟩ Hr1 Hr2
  ihave Ht1 := BigSepL.bigSepL_mem hi1 $$ Hr1
  ihave Ht2 := BigSepL.bigSepL_mem hi2 $$ Hr2
  iapply ticket_non_duplicable id i i rfl $$ Ht1 Ht2

/-- the tickets of the set of a duplicate-free list, split into the list's singletons (the induction of
`alloc_tickets_aux_generic`'s proof). -/
private theorem tickets_of_set (γ : GName) : ∀ (ks : List Int), Forall (fun i => i ≠ NO_TICKET) ks → ks.Nodup →
    iOwn (F := constOF TicketSetR) (GF := GF) γ (.valid (LawfulSet.ofList ks : gset Int)) ⊢ [∗list] i ∈ ks, ticket_aux γ i
  | [], _, _ => by rw [BigSepL.bigSepL_nil.to_eq]; exact affine
  | k :: ks, h1, h2 => by
    rw [BigSepL.bigSepL_cons.to_eq]
    have hk : k ∉ ks := (List.nodup_cons.mp h2).1
    have hdisj : ({k} : gset Int) ## LawfulSet.ofList ks :=
      LawfulSet.disjoint_singleton_left.mpr (fun hm => hk (LawfulSet.mem_ofList.mpr hm))
    have : (LawfulSet.ofList (k :: ks) : gset Int) = {k} ∪ LawfulSet.ofList ks := by
      rw [LawfulSet.ofList_cons]
      apply LawfulSet.ext; intro x
      rw [LawfulSet.mem_insert, LawfulSet.mem_union, LawfulSet.mem_singleton]
    rw [this, ← DisjointLeibnizSet.disj_op_union hdisj, iOwn_op.to_eq]
    iintro ⟨Hk, Hks⟩
    isplitl [Hk]
    · unfold ticket_aux; iframe Hk
      exact pure_intro (h1 k (List.mem_cons_self ..))
    · iapply tickets_of_set γ ks (fun i hi => h1 i (List.mem_cons_of_mem k hi)) (List.nodup_cons.mp h2).2
      iexact Hks

/-- `spinlock_def.v:123`: the tickets of a duplicate-free list, none `NO_TICKET`, allocated at once. -/
theorem alloc_tickets_aux_generic (ks : List Int) (h1 : Forall (fun i => i ≠ NO_TICKET) ks) (h2 : ks.Nodup) :
    ⊢@{IProp GF} |==> ∃ γ, [∗list] i ∈ ks, ticket_aux γ i := by
  imod iOwn_alloc (F := constOF TicketSetR) (.valid (LawfulSet.ofList ks : gset Int)) DisjointLeibnizSet.valid_set
    with ⟨%γ, Hγ⟩
  imodintro; iexists γ
  iapply tickets_of_set γ ks h1 h2
  iexact Hγ

private theorem range_no_NO_TICKET : Forall (fun i => i ≠ NO_TICKET) (range 0 (LAST_TICKET + 1)) := by
  intro i hi
  have h := elem_of_seqZ.mp hi
  simp only [LAST_TICKET, NO_TICKET] at h ⊢
  omega

/-- `spinlock_def.v:144`. -/
theorem alloc_tickets_aux : ⊢@{IProp GF} |==> ∃ γ, [∗list] i ∈ range 0 (LAST_TICKET + 1), ticket_aux γ i :=
  alloc_tickets_aux_generic _ range_no_NO_TICKET (seqZ_nodup _ _)

/-- `spinlock_def.v:152`. -/
theorem alloc_auth_owner (i : Int) : ⊢@{IProp GF} |==> ∃ γ, owner_auth γ i ∗ owner_frag γ i := by
  imod iOwn_alloc (F := constOF OwnerR) (ExclAuth.auth i • ExclAuth.frag i) ExclAuth.valid with ⟨%γ, H⟩
  imodintro; iexists γ
  unfold owner_auth owner_frag
  icases iOwn_op.mp $$ H with ⟨H1, H2⟩
  iframe H1 H2

/-- `spinlock_def.v:167`. -/
theorem owner_auth_agree (γ : GName) (i j : Int) : owner_auth (GF := GF) γ i -∗ owner_frag γ j -∗ ⌜i = j⌝ := by
  unfold owner_auth owner_frag
  iintro H1 H2
  ihave H := iOwn_op.mpr $$ [H1 H2]
  · iframe H1 H2
  ihave H := iOwn_cmraValid $$ H
  icases internalCmraValid_discrete (A := OwnerR) $$ H with %hv
  exact pure_intro (ExclAuth.agree hv)

end tickets

section token
variable {GF : BundledGFunctors} [LockG GF] [SpinlockG GF]
/-- `spinlock_def.v:40`: the lock token with the owner's authoritative counter. -/
def spinlock_token (id : lock_id) (l : List String) : IProp GF :=
  iprop(∃ i : Int, lock_token id.γ_lock l ∗ owner_auth id.γ_owner i)
@[li_instance] instance (priority := 1001 - 0) spinlock_token_timeless (id : lock_id) (l : List String) :
    Timeless (spinlock_token (GF := GF) id l) := by
  unfold spinlock_token; infer_instance

/-- `spinlock_def.v:174`: the lock's token, every ticket and the owner's fragment, allocated at once. The proof-mode
steps run over a variable list of tickets, the range instantiated at the end: with the range literal in the hypothesis
environment, the kernel's check of the proof-mode steps evaluates the list (65535 tickets), a deep recursion. -/
theorem alloc_lock_token_and_tickets :
    ⊢@{IProp GF} |==> ∃ id : lock_id, spinlock_token id [] ∗ ticket_range id 0 (LAST_TICKET + 1) ∗ owner_frag id.γ_owner 0 := by
  have key : ∀ (l : List Int), (⊢@{IProp GF} |==> ∃ γ, [∗list] i ∈ l, ticket_aux γ i) →
      ⊢@{IProp GF} |==> ∃ id : lock_id, spinlock_token id [] ∗ ([∗list] i ∈ l, ticket id i) ∗ owner_frag id.γ_owner 0 := by
    intro l halloc
    imod alloc_lock_token with ⟨%γl, Hγl⟩
    imod halloc with ⟨%γt, Hγt⟩
    imod alloc_auth_owner 0 with ⟨%γo, Hauth, Hfrag⟩
    imodintro; iexists ⟨γl, γt, γo⟩
    unfold spinlock_token ticket
    dsimp only
    isplitl [Hγl Hauth]
    · iexists 0; iframe Hγl Hauth
    · iframe Hγt Hfrag
  rw [ticket_range_eq]; unfold ticket_range_def
  exact key _ alloc_tickets_aux
end token

section type
variable {GF : BundledGFunctors} [TypeG GF] [LockG GF] [SpinlockG GF]

omit [LockG GF] in
/-- `spinlock_def.v:159` (under `typeG`'s fancy update). -/
theorem owner_auth_update (γ : GName) (E : CoPset) (i j k : Int) :
    owner_auth (GF := GF) γ i -∗ owner_frag γ j ={E}=∗ owner_auth γ k ∗ owner_frag γ k := by
  unfold owner_auth owner_frag
  iintro H1 H2
  ihave H := iOwn_op.mpr $$ [H1 H2]
  · iframe H1 H2
  imod iOwn_update (γ := γ) (ExclAuth.update (a := i) (b := j) (a' := k)) $$ H with H
  imodintro
  icases iOwn_op.mp $$ H with ⟨H1, H2⟩
  iframe H1 H2

/-- `spinlock_def.v:186`: `OwnConstraint (λ β, match β with Own => P | Shr => inv N P)`. -/
@[li_instance] instance (priority := 1001 - 0) inv_own_constraint (N : Namespace) (P : IProp GF) :
    OwnConstraint (fun β : OwnState => match β with | .Own => P | .Shr => inv N P) where
  own_constraint_persistent := by dsimp only; infer_instance
  own_constraint_share E _ := by
    dsimp only
    iintro H
    iapply inv_alloc N E P
    iintro !>; iexact H

/-- `spinlock_def.v:193`. -/
def with_invariant (ty : RefinedType GF) (N : Namespace) (P : IProp GF) : RefinedType GF :=
  own_constrained (fun β : OwnState => match β with | .Own => P | .Shr => inv N P) ty

/-- `spinlock_def.v:196`: the lock's invariant over its two fields. -/
def hyp_spinlock_t_invariant (id : lock_id) (p1 p2 : loc) : IProp GF := iprop(
  ∃ owner next : Int,
    p1 ◁ₗ owner @@ int u16 ∗
    p2 ◁ₗ next @@ int u16 ∗
    ⌜owner ≤ next ∧ owner ≠ NO_TICKET⌝ ∗
    owner_frag id.γ_owner owner ∗
    ticket_range id 0 owner ∗
    ticket_range id next (LAST_TICKET + 1) ∗
    ((ticket id owner ∗ ⌜owner < next⌝) ∨ spinlock_token id []))

/-- `spinlock_def.v:207`. -/
@[li_instance] instance (priority := 1001 - 0) hyp_spinlock_t_timeless (id : lock_id) (o n : loc) :
    Timeless (hyp_spinlock_t_invariant (GF := GF) id o n) := by
  unfold hyp_spinlock_t_invariant; infer_instance

/-- `spinlock_def.v:210`: the lock type — two placed fields under the invariant. -/
def hyp_spinlock_t (id : lock_id) : RefinedType GF :=
  ty_of_rty (tyexists (fun p1 : loc => ty_of_rty (tyexists (fun p2 : loc =>
    with_invariant (struct struct_hyp_spinlock [place p1, place p2]) lockN (hyp_spinlock_t_invariant id p1 p2)))))

/-- `spinlock_def.v:217`. -/
@[li_instance] instance (priority := 1001 - 0) with_lock_id_hyp_spinlock_t (id : lock_id) :
    WithLockId (hyp_spinlock_t (GF := GF) id) id.γ_lock := ⟨trivial⟩
end type

/-! `spinlock_def.v:220`: `Global Typeclasses Opaque hyp_spinlock_t lock_token` (`lock_token`'s the typing package's). -/
hint_opaque hyp_spinlock_t : typeclass_instances
end RefinedCExamples.linux.pkvm.spinlock.spinlock_def
