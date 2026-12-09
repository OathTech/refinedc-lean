import RefinedC.Adequacy
import RefinedC.Caesium.ExecSound
import RefinedCExamples.examples.mpool_simpl.generated_proof_main
import RefinedCExamples.examples.mpool_simpl.generated_proof_mpool_get
import RefinedCExamples.examples.mpool_simpl.generated_proof_mpool_init
import RefinedCExamples.examples.mpool_simpl.generated_proof_mpool_put

/-!
# Whole-program adequacy applied to generated proofs: `mpool_simpl`

The counterpart of upstream RefinedC's `tutorial/adequacy/adequacy.v`, which applies `refinedc_adequacy` to the
generated typing theorems of a closed program and concludes that no thread gets stuck. Upstream's program is the
tutorial's `t05_main.c` with the list, the allocator, the spinlock and the latch. Two of its seventeen functions,
`talloc` and `t03_list`'s `test`, have no proof in this repository's examples, and adequacy needs a derivation for
every function that can be called, so that program cannot be closed here. This module does the same for the nearest
program the examples close: `examples/mpool_simpl.c`, whose `main` takes two global buffers, calls `mpool_init`,
`mpool_put` twice and `mpool_get` twice, and asserts both results non-null.

The proof follows upstream's: allocate the globals, split the function table into its persistent entries, obtain
each function's `typed_function` from its generated theorem (`type_mpool_init`, `type_mpool_get`, `type_mpool_put`,
`type_main`, imported and not restated), give `main` its typed pointer and its precondition. Upstream closes the
derivations by Löb induction because its call graph is arbitrary; here `main` is the only caller and its theorem takes
the callees' typed pointers as hypotheses, so they are supplied directly.

`mpool_adequate` is the theorem. `mpool_premises_satisfiable` shows that its hypotheses about the initial state can
be met together.
-/

namespace RefinedCTest.Adequacy.Tutorial
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open Language.Notation
open RefinedCExamples.examples.mpool_simpl.generated_code RefinedCExamples.examples.mpool_simpl.generated_spec
open RefinedCExamples.examples.mpool_simpl

/-- A function-table entry and a derivation for its function give the function pointer's typing. -/
theorem fnptr_intro {GF : BundledGFunctors} [TypeG GF] {A : Type} (a : addr) (fn : function)
    (fp : A → FnParams GF) :
    fntbl_entry (ProvFnPtr, a) fn ⊢
      iprop(typed_function fn fp -∗ (fn_loc a @@ function_ptr fp).ty_own_val (val_of_loc (fn_loc a))) := by
  dsimp only [with_refinement_mk, function_ptr, function_ptr_type, fn_loc]
  iintro Hf Ht
  iexists fn
  isplit
  · exact pure_intro rfl
  isplitl [Hf]
  · iexact Hf
  · inext; iexact Ht

section adequate
variable (loc_e1 loc_e2 : loc) (addr_mpool_init addr_mpool_get addr_mpool_put addr_main : addr)

/-- The program's functions, `main` linked against the addresses of the three it calls. -/
def functions : List function := [
  impl_mpool_init, impl_mpool_get, impl_mpool_put,
  impl_main loc_e1 loc_e2 (fn_loc addr_mpool_get) (fn_loc addr_mpool_init) (fn_loc addr_mpool_put)]

/-- Their addresses, in the same order. -/
def function_addrs : List addr := [addr_mpool_init, addr_mpool_get, addr_mpool_put, addr_main]

/-- The two global buffers. -/
def initial_heap_locs : List loc := [loc_e1, loc_e2]

/-- Their initial contents: uninitialised, of the size the specification gives them. -/
def initial_heap_values : List val :=
  [List.replicate ENTRY_LAYOUT.ly_size MPoison, List.replicate ENTRY_LAYOUT.ly_size MPoison]

/-- The names the specification of `main` refers to the globals by. -/
def global_locs : gmap String loc := <["e1" := loc_e1]> (<["e2" := loc_e2]> ∅)

/-- From the initial state — the two globals allocated in the empty heap at locations aligned for their layout, the
four functions in the function table at distinct addresses — every configuration reachable by the thread running
`main` is not stuck: each expression of the thread pool is a value or can step. -/
theorem mpool_adequate (n : Nat) (κs : List Empty) (t2 : List runtime_expr) (σ2 : state) (hs : heap_state)
    (σ : state)
    (hly1 : has_layout_loc loc_e1 ENTRY_LAYOUT) (hly2 : has_layout_loc loc_e2 ENTRY_LAYOUT)
    (halloc : alloc_new_blocks initial_heap_state .GlobalAlloc (initial_heap_locs loc_e1 loc_e2)
      initial_heap_values hs)
    (hσ : σ = ⟨hs, fn_lists_to_fns (function_addrs addr_mpool_init addr_mpool_get addr_mpool_put addr_main)
      (functions loc_e1 loc_e2 addr_mpool_init addr_mpool_get addr_mpool_put)⟩)
    (hnd : (function_addrs addr_mpool_init addr_mpool_get addr_mpool_put addr_main).Nodup)
    (hsteps : ([fn_loc addr_main].map initial_prog, σ) -<κs>->ₜₚ^[n] (t2, σ2)) :
    ∀ e2 ∈ t2, ¬ Stuck e2 σ2 := by
  apply refinedc_adequacy typeGF [fn_loc addr_main] _ (initial_heap_locs loc_e1 loc_e2) initial_heap_values
    n t2 σ2 κs hs σ halloc hσ ?_ hsteps
  intro _
  refine ⟨global_locs loc_e1 loc_e2, ∅, ?_⟩
  letI : GlobalG typeGF := ⟨global_locs loc_e1 loc_e2, ∅⟩
  have hg1 : GlobalG.global_locs (GF := typeGF) !! "e1" = some loc_e1 := by
    show global_locs loc_e1 loc_e2 !! "e1" = some loc_e1
    simp [global_locs, MapInsert.insert, Lookup.lookup]
  have hg2 : GlobalG.global_locs (GF := typeGF) !! "e2" = some loc_e2 := by
    show global_locs loc_e1 loc_e2 !! "e2" = some loc_e2
    simp [global_locs, MapInsert.insert, Lookup.lookup, Std.ExtTreeMap.getElem_insert]
  simp only [function_addrs, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨h1, h2, h3, -⟩ := hnd
  dsimp only [initial_heap_locs, initial_heap_values, function_addrs, functions]
  iintro ⟨He1, He2, _⟩ Hfn
  icases fn_lists_to_fns_cons _ _ _ _ rfl (by simp [h1]) $$ Hfn with ⟨#Hinit, Hfn⟩
  icases fn_lists_to_fns_cons _ _ _ _ rfl (by simp [h2]) $$ Hfn with ⟨#Hget, Hfn⟩
  icases fn_lists_to_fns_cons _ _ _ _ rfl (by simp [h3]) $$ Hfn with ⟨#Hput, Hfn⟩
  icases fn_lists_to_fns_cons _ _ _ _ rfl (by simp) $$ Hfn with ⟨#Hmain, _⟩
  imodintro
  ihave #Tinit : typed_function impl_mpool_init (type_of_mpool_init (GF := typeGF)) $$ []
  · iapply generated_proof_mpool_init.type_mpool_init
  ihave #Tget : typed_function impl_mpool_get (type_of_mpool_get (GF := typeGF)) $$ []
  · iapply generated_proof_mpool_get.type_mpool_get
  ihave #Tput : typed_function impl_mpool_put (type_of_mpool_put (GF := typeGF)) $$ []
  · iapply generated_proof_mpool_put.type_mpool_put
  ihave #Tmain := generated_proof_main.type_main (GF := typeGF) loc_e1 loc_e2 (fn_loc addr_mpool_get)
    (fn_loc addr_mpool_init) (fn_loc addr_mpool_put) hg1 hg2 $$ [] [] []
  · iapply fnptr_intro addr_mpool_get impl_mpool_get $$ Hget Tget
  · iapply fnptr_intro addr_mpool_init impl_mpool_init $$ Hinit Tinit
  · iapply fnptr_intro addr_mpool_put impl_mpool_put $$ Hput Tput
  rw [BigSepL.bigSepL_singleton.to_eq]
  iexists iprop(global_with_type "e1" .Own (uninit ENTRY_LAYOUT) ∗ global_with_type "e2" .Own (uninit ENTRY_LAYOUT))
  isplitr
  · have hspec : type_of_main (GF := typeGF) = main_type iprop(global_with_type "e1" .Own (uninit ENTRY_LAYOUT) ∗
        global_with_type "e2" .Own (uninit ENTRY_LAYOUT)) := rfl
    rw [hspec]
    iapply fnptr_intro addr_main _ (main_type _) $$ Hmain Tmain
  isplitl [He1]
  · unfold global_with_type
    iexists loc_e1
    isplit
    · exact pure_intro hg1
    iapply (uninit_own_spec loc_e1 ENTRY_LAYOUT).mpr
    unfold heap_mapsto_layout
    iexists _
    iframe He1
    ipureintro
    exact ⟨List.length_replicate, hly1⟩
  · unfold global_with_type
    iexists loc_e2
    isplit
    · exact pure_intro hg2
    iapply (uninit_own_spec loc_e2 ENTRY_LAYOUT).mpr
    unfold heap_mapsto_layout
    iexists _
    iframe He2
    ipureintro
    exact ⟨List.length_replicate, hly2⟩

end adequate

/-- The hypotheses of `mpool_adequate` about the initial state hold of some locations, heap and addresses: the
executable allocator finds the two globals (`decide` runs it). -/
theorem mpool_premises_satisfiable : ∃ (loc_e1 loc_e2 : loc) (hs : heap_state),
    has_layout_loc loc_e1 ENTRY_LAYOUT ∧ has_layout_loc loc_e2 ENTRY_LAYOUT ∧
    alloc_new_blocks initial_heap_state .GlobalAlloc (initial_heap_locs loc_e1 loc_e2) initial_heap_values hs ∧
    (function_addrs 0 1 2 3).Nodup := by
  have hsome : (Exec.alloc_new_blocks? ⟨⟨initial_heap_state, ∅⟩, ⟨16, 0⟩⟩ .GlobalAlloc
      [ENTRY_LAYOUT, ENTRY_LAYOUT] initial_heap_values).isSome = true := by decide
  obtain ⟨⟨ls, es⟩, hrun⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨halloc, hly, -⟩ := Exec.alloc_new_blocks?_sound _ _ _ _ _ _ hrun
  cases hly with
  | cons hly1 hly =>
    cases hly with
    | cons hly2 hly =>
      cases hly
      exact ⟨_, _, _, hly1, hly2, halloc, by decide⟩
end RefinedCTest.Adequacy.Tutorial
