import RefinedC.Iris.AllocFacts

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:358–435 (BSD).
Bounds split, offset and physical readout retain Coq's bounds, including the
one-past endpoint. No liveness assertion is inferred from bounds metadata.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [HeapG GF]

theorem loc_in_bounds_split (l : loc) (n m : Nat) :
    loc_in_bounds (GF := GF) l n ∗ loc_in_bounds (l +ₗ (n : Int)) m ⊣⊢
      loc_in_bounds l (n + m) := by
  constructor
  · unfold loc_in_bounds
    iintro ⟨⟨%id, %al, %hp, %hs, %he, %hr, #H1⟩,
      ⟨%id2, %al2, %hp2, %hs2, %he2, %hr2, #H2⟩⟩
    have hi : id2 = id := by
      dsimp [shift_loc] at hp2
      rw [hp] at hp2
      exact (Option.some.inj (prov.ProvAlloc.inj hp2)).symm
    subst id2
    ihave %ha := alloc_meta_agree $$ H2 H1
    iexists id, al
    have hend : l.2 + ((n + m : Nat) : Int) ≤ al_end al := by
      rcases ha with ⟨hstart, hlen⟩
      dsimp [shift_loc, al_end] at he2 ⊢
      rw [hstart, hlen] at he2
      omega_loc
    iframe H1 %hp %hs %hend %hr
  · unfold loc_in_bounds
    iintro ⟨%id, %al, %hp, %hs, %he, %hr, #H⟩
    isplit
    · iexists id, al
      have hend : l.2 + (n : Int) ≤ al_end al := by omega_loc
      iframe H %hp %hs %hend %hr
    · iexists id, al
      have hp' : (l +ₗ (n : Int)).1 = ProvAlloc (some id) := hp
      have hs' : al.al_start ≤ (l +ₗ (n : Int)).2 := by dsimp [shift_loc]; omega_loc
      have he' : (l +ₗ (n : Int)).2 + (m : Int) ≤ al_end al := by
        dsimp [shift_loc]; omega_loc
      iframe H %hp' %hs' %he' %hr

theorem loc_in_bounds_split_mul_S (l : loc) (n m : Nat) :
    loc_in_bounds (GF := GF) l n ∗ loc_in_bounds (l +ₗ (n : Int)) (n * m) ⊣⊢
      loc_in_bounds l (n * (m + 1)) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (n * m) n]
  exact loc_in_bounds_split l n (n * m)

theorem loc_in_bounds_shorten (l : loc) (n m : Nat) (hm : m ≤ n) :
    loc_in_bounds (GF := GF) l n ⊢ loc_in_bounds l m := by
  unfold loc_in_bounds
  iintro ⟨%id, %al, %hp, %hs, %he, %hr, H⟩
  iexists id, al
  have he' : l.2 + (m : Int) ≤ al_end al := by omega_loc
  iframe H %hp %hs %he' %hr

theorem loc_in_bounds_offset (l1 l2 : loc) (n m : Nat)
    (hp : l1.1 = l2.1) (hs : l1.2 ≤ l2.2)
    (he : l2.2 + (m : Int) ≤ l1.2 + (n : Int)) :
    loc_in_bounds (GF := GF) l1 n ⊢ loc_in_bounds l2 m := by
  unfold loc_in_bounds
  iintro ⟨%id, %al, %hp1, %hs1, %he1, %hr, H⟩
  iexists id, al
  have hp2 : l2.1 = ProvAlloc (some id) := hp.symm.trans hp1
  have hs2 : al.al_start ≤ l2.2 := by omega_loc
  have he2 : l2.2 + (m : Int) ≤ al_end al := by omega_loc
  iframe H %hp2 %hs2 %he2 %hr

theorem loc_in_bounds_to_heap_loc_in_bounds (l : loc) (σ : state) (n : Nat) :
    ⊢@{IProp GF} loc_in_bounds l n -∗ state_ctx σ -∗
      ⌜heap_state_loc_in_bounds l n σ.st_heap⌝ := by
  unfold loc_in_bounds state_ctx heap_state_ctx
  iintro ⟨%id, %al, %hp, %hs, %he, %hr, H⟩ ⟨⟨_, _, Hctx, _⟩, _⟩
  ihave %hm := alloc_meta_lookup $$ Hctx H
  ipureintro
  obtain ⟨al', hl, ⟨hsame, hlen⟩, _⟩ := hm
  refine ⟨id, al', hp, hl, ?_, ?_, ?_⟩
  · simpa only [allocation_in_range, al_end, hsame, hlen] using hr
  · simpa only [hsame] using hs
  · simpa only [al_end, hsame, hlen] using he

theorem loc_in_bounds_ptr_in_range (l : loc) (n : Nat) :
    loc_in_bounds (GF := GF) l n ⊢
      ⌜min_alloc_start ≤ l.2 ∧ l.2 + (n : Int) ≤ max_alloc_end⌝ := by
  unfold loc_in_bounds
  iintro ⟨%id, %al, %hp, %hs, %he, %hr, _⟩
  ipureintro
  rcases hr with ⟨hmin, hmax⟩
  constructor <;> omega_loc

theorem loc_in_bounds_in_range_size_t (l : loc) (n : Nat) :
    loc_in_bounds (GF := GF) l n ⊢ ⌜l.2 ∈ size_t⌝ := by
  iintro H
  ihave %h := loc_in_bounds_ptr_in_range $$ H
  ipureintro
  change 1 ≤ l.2 ∧ l.2 + (n : Int) ≤ 18446744073709551614 at h
  change 0 ≤ l.2 ∧ l.2 ≤ 18446744073709551615
  constructor <;> omega_loc

theorem loc_in_bounds_has_alloc_id (l : loc) (n : Nat) :
    loc_in_bounds (GF := GF) l n ⊢ ⌜∃ id, l.1 = ProvAlloc (some id)⌝ := by
  unfold loc_in_bounds
  iintro ⟨%id, %al, %hp, _⟩
  exact pure_intro ⟨id, hp⟩

end RefinedC.Iris
