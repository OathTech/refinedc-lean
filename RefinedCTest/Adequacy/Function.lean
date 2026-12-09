import RefinedC.Adequacy
import RefinedC.Iris.ScalarInit
import RefinedC.Caesium.ExecSound
import RefinedCExamples.tutorial.t01_basic.generated_proof_add1

/-!
# Function adequacy applied to a generated proof: `add1`

`type_add1` is the generated typing theorem of `int add1(int a) { return a + 1; }` from the tutorial's
`t01_basic.c`: it is imported here, not restated. `function_adequacy` turns it into a statement about Caesium's step
relation in which no separation-logic term is left:

* `add1_adequate`: from the installed frame of `impl_add1` whose argument slot `l` is a live four-byte stack
  allocation holding an encoding of `n`, with `n + 1 ≤ max_int i32`, under any caller context `K` and in any state
  satisfying the heap invariant, no configuration reached before the activation's matching return is stuck, and at
  every matching return the returned value decodes to `n + 1` (`int_readout`).
* `add1_adequate_alloc`: the same from the state Caesium's own `alloc_new_block` produces for the slot, which is how
  the call step allocates it.
* `add1_41`: a closed instance. A slot holding 41 can be allocated in the empty heap, and every return is 42.

`add1` calls no function, so the table of callees is empty. What is not shown: that the activation returns at all
(the second conjunct says what a return carries, not that there is one), and anything about the caller after the
return.
-/

namespace RefinedCTest.Adequacy.Function
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Adequacy
open Iris Iris.BI Iris.ProofMode
open RefinedCExamples.tutorial.t01_basic.generated_code RefinedCExamples.tutorial.t01_basic.generated_spec
open RefinedCExamples.tutorial.t01_basic

/-- The erasure is monotone in the assertion. -/
theorem erase_mono {GF : BundledGFunctors} (P Q : AssertionFamily GF) (σ : state)
    (h : ∀ G : RefinedCG GF, P G ⊢ Q G) (hP : erase P σ) : erase Q σ := by
  intro ψ hψ
  apply hP ψ
  intro G
  exact (sep_mono .rfl (h G)).trans (hψ G)

/-- The fragments of a state hold an `i32` slot that the state physically contains: the slot's bytes as the integer's
ownership, and the allocation's metadata and liveness as `freeable`. This is the content of `realises` for one
argument slot. -/
theorem int_slot_from_fragments {GF : BundledGFunctors} [G : HeapG GF] (σ : state) (l : loc) (n : Int)
    (id : alloc_id) (bs : val)
    (hinv : heap_state_invariant σ.st_heap)
    (hp : l.1 = ProvAlloc (some id))
    (hal : σ.st_heap.hs_allocs !! id = some ⟨l.2, (it_layout i32).ly_size, true, .StackAlloc⟩)
    (ha : has_layout_loc l (it_layout i32))
    (hd : val_to_Z bs i32 = some n)
    (hb : ∀ (i : Nat) b, bs[i]? = some b →
      σ.st_heap.hs_heap !! (l.2 + (i : Int)) = some (HeapCell id (RSt 0) b)) :
    fragments G σ ⊢ iprop(IntOwn l n ∗ freeable l (it_layout i32).ly_size .StackAlloc) := by
  have hlen : bs.length = (it_layout i32).ly_size := val_to_Z_length bs i32 n hd
  have hend : l.2 + (bs.length : Int) ≤
      al_end ⟨l.2, (it_layout i32).ly_size, true, .StackAlloc⟩ := by
    rw [hlen]; exact Int.le_refl _
  unfold fragments
  iintro ⟨Hbytes, #Hmeta, Halive, _⟩
  ihave ⟨Hscalar, _⟩ := byte_slice (HeapG.heap_name GF) σ l id _ bs ⟨∅, ∅, ∅⟩ hp hal (Int.le_refl _) hend hb
    ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
    ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩ $$ Hbytes
  unfold MetaFragments AliveFragments
  ihave #Hm := BigSepM.bigSepM_lookup hal $$ Hmeta
  ihave Ha := BigSepM.bigSepM_lookup hal $$ Halive
  isplitl [Hscalar]
  · iapply int_own_from_bytes l n id _ bs hp (Int.le_refl _) hend (hinv.2.2.1 id _ hal) hd ha $$ Hm Hscalar
  · unfold freeable
    iexists id
    iframe Hm Ha
    exact pure_intro hp

/-- `add1`'s specification as the adequacy statement takes it. The generated specification is stated over a table of
globals; `add1` uses none, so the table is empty. -/
def add1_spec : FnSpec typeGF where
  A := Int
  fp G := letI := G; letI : TypeG typeGF := ⟨G⟩; letI : GlobalG typeGF := ⟨∅, ∅⟩; type_of_add1

/-- `function_adequacy` at `type_add1`, with every premise discharged and the postcondition read out. -/
theorem add1_adequate (K : List lang_ectx) (l : loc) (n : Int) (σ₁ : state) (id : alloc_id) (bs : val)
    (hinv : heap_state_invariant σ₁.st_heap)
    (hp : l.1 = ProvAlloc (some id))
    (hal : σ₁.st_heap.hs_allocs !! id = some ⟨l.2, (it_layout i32).ly_size, true, .StackAlloc⟩)
    (ha : has_layout_loc l (it_layout i32))
    (hd : val_to_Z bs i32 = some n)
    (hb : ∀ (i : Nat) b, bs[i]? = some b →
      σ₁.st_heap.hs_heap !! (l.2 + (i : Int)) = some (HeapCell id (RSt 0) b))
    (hn : n + 1 ≤ max_int i32) :
    let μ : Activation := ⟨K, installedFrame impl_add1 [l] []⟩
    let c₁ : Cfg := ⟨fill K (installed μ.frame), σ₁⟩
    SafeUntilBoundary noExit μ c₁ ∧
    ∀ c c' v, Prefix noExit μ c₁ c → Return μ c c' v → val_to_Z v i32 = some (n + 1) := by
  have hlen : bs.length = (it_layout i32).ly_size := val_to_Z_length bs i32 n hd
  have had := function_adequacy typeGF impl_add1 add1_spec n []
    (fun G => by
      letI := G; letI : TypeG typeGF := ⟨G⟩; letI : GlobalG typeGF := ⟨∅, ∅⟩
      dsimp only [add1_spec]
      iintro _
      iapply generated_proof_add1.type_add1)
    (fun G => by
      letI := G; letI : TypeG typeGF := ⟨G⟩
      unfold fnptrs
      exact .rfl)
    K [l] [] σ₁ (fun e he => by cases he) (fun _ => iprop(True))
    (by
      refine ⟨hinv, fun G => ?_⟩
      letI := G; letI : TypeG typeGF := ⟨G⟩
      iintro ⟨_, Hfrag⟩
      ihave ⟨Hint, Hfree⟩ := int_slot_from_fragments σ₁ l n id bs hinv hp hal ha hd hb $$ Hfrag
      imodintro
      dsimp only [installedArguments, add1_spec, type_of_add1, FP_wf, impl_add1, installedFrame]
      have hfree : ([∗list] p ∈ [(l, it_layout i32)], freeable (GF := typeGF) p.1 p.2.ly_size .StackAlloc) ⊣⊢
          freeable l (it_layout i32).ly_size .StackAlloc := BigSepL.bigSepL_singleton
      isplitl [Hint Hfree]
      · isplitl [Hint Hfree]
        · isplitl [Hint]
          · iapply BigSepL2.bigSepL2_cons.mpr
            isplitl [Hint]
            · unfold IntOwn
              dsimp only [with_refinement_mk, int, int_inner_type, heap_mapsto_own_state]
              iexact Hint
            · iapply BigSepL2.bigSepL2_nil.mpr; itrivial
          isplitr
          · iapply BigSepL2.bigSepL2_nil.mpr; itrivial
          isplitr
          · exact pure_intro hn
          · simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.append_nil]
            iapply hfree.mpr $$ Hfree
        · itrivial
      · itrivial)
  refine ⟨had.1, fun c c' v hpre hret => ?_⟩
  apply int_readout typeGF i32 (n + 1) v (fun _ => iprop(True)) c'.store
  apply erase_mono _ _ _ ?_ (had.2 c c' v hpre hret)
  intro G
  letI := G; letI : TypeG typeGF := ⟨G⟩
  dsimp only [callPost, functionPost, add1_spec]
  iintro ⟨⟨%y, Hv, _⟩, _⟩
  obtain ⟨⟩ : Unit := y
  dsimp only [type_of_add1, FP_wf, mk_FR]
  isplitl [Hv]
  · iexact Hv
  · itrivial

/-- `add1_adequate` from the state after Caesium allocates the argument slot. -/
theorem add1_adequate_alloc (K : List lang_ectx) (l : loc) (n : Int) (σ₀ : state) (hs₁ : heap_state) (bs : val)
    (hinv : heap_state_invariant σ₀.st_heap)
    (halloc : alloc_new_block σ₀.st_heap .StackAlloc l bs hs₁)
    (ha : has_layout_loc l (it_layout i32))
    (hd : val_to_Z bs i32 = some n)
    (hn : n + 1 ≤ max_int i32) :
    let μ : Activation := ⟨K, installedFrame impl_add1 [l] []⟩
    let c₁ : Cfg := ⟨fill K (installed μ.frame), ⟨hs₁, σ₀.st_fntbl⟩⟩
    SafeUntilBoundary noExit μ c₁ ∧
    ∀ c c' v, Prefix noExit μ c₁ c → Return μ c c' v → val_to_Z v i32 = some (n + 1) := by
  have hinv₁ := alloc_new_block_invariant _ _ _ _ _ halloc hinv
  have hlen : bs.length = (it_layout i32).ly_size := val_to_Z_length bs i32 n hd
  cases halloc
  rename_i aid _ _ _ _
  have hp : l.1 = ProvAlloc (some aid) := by assumption
  refine add1_adequate K l n _ aid bs hinv₁ hp ?_ ha hd ?_ hn
  · rw [← hlen]
    simp [MapInsert.insert, Lookup.lookup]
  · intro i b hi
    have hlt : i < bs.length := (List.getElem?_eq_some_iff.mp hi).1
    have hin := heap_update_lookup_in_range (l.2 + (i : Int)) l.2 bs (fun _ => aid) (fun _ => RSt 0)
      σ₀.st_heap.hs_heap ⟨by omega_loc, by omega_loc⟩
    have hsub : l.2 + (i : Int) - l.2 = (i : Int) := by omega_loc
    simp only [RefinedC.Caesium.heap_alloc]
    rw [hin, hsub]
    simp [Z.to_nat, Lookup.lookup, hi]

/-- The empty heap satisfies the heap invariant. -/
theorem empty_heap_invariant : heap_state_invariant initial_heap_state := by
  simp only [heap_state_invariant, heap_state_heap_cell_in_range_alloc, heap_state_heap_cell_alloc_alive,
    heap_state_alloc_in_range, heap_state_alloc_disjoint, heap_state_alloc_alive_in_heap,
    initial_heap_state, Lookup.lookup, Std.ExtTreeMap.getElem?_empty, reduceCtorEq, false_implies, forall_const]
  exact ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ => trivial⟩

/-- A closed instance: the premises of `add1_adequate_alloc` hold of a slot allocated in the empty heap (the
executable allocator finds one; `decide` runs it), and from there `add1` is safe and returns 42. -/
theorem add1_41 : ∃ (l : loc) (hs₁ : heap_state),
    alloc_new_block initial_heap_state .StackAlloc l (i2v 41 i32) hs₁ ∧
    ∀ K : List lang_ectx,
      let μ : Activation := ⟨K, installedFrame impl_add1 [l] []⟩
      let c₁ : Cfg := ⟨fill K (installed μ.frame), ⟨hs₁, ∅⟩⟩
      SafeUntilBoundary noExit μ c₁ ∧
      ∀ c c' v, Prefix noExit μ c₁ c → Return μ c c' v → val_to_Z v i32 = some 42 := by
  have hsome : (Exec.alloc_new_block? ⟨⟨initial_heap_state, ∅⟩, ⟨16, 0⟩⟩ .StackAlloc (it_layout i32)
      (i2v 41 i32)).isSome = true := by decide
  obtain ⟨⟨l, es⟩, hrun⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨halloc, hly, -⟩ := Exec.alloc_new_block?_sound _ _ _ _ _ _ hrun
  refine ⟨l, es.σ.st_heap, halloc, fun K => ?_⟩
  exact add1_adequate_alloc K l 41 ⟨initial_heap_state, ∅⟩ es.σ.st_heap (i2v 41 i32) empty_heap_invariant halloc hly
    (by decide) (by decide)

end RefinedCTest.Adequacy.Function
