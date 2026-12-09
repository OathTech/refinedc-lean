import RefinedC.Typing.Globals
import RefinedC.Typing.FunctionCall
import RefinedC.Typing.IntFacts
import RefinedC.Iris.AdequacyResources
import RefinedC.Iris.StateInit
import RefinedC.Iris.HeapAlloc
/-!
FOLLOWED: RefinedC 2e89846b, typing/adequacy.v:10–100 (BSD).
Complete logical declarations. The candidate's invariant/later-credit memberships
are combined with HeapPreG; typeGF reuses the already checked collection. Empty
physical state is initialized by state_init, then the source global-allocation
update is applied. All thread mains are called through the source function rule;
not-stuckness is restated as the proved equivalent port Stuck negation.
Coq subG inference becomes explicit membership instances; proof-search tactics
remain outside this cycle. The source list-length premise is retained.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open Language.Notation
class TypePreG (GF : BundledGFunctors) extends HeapPreG GF, InvGpreS GF
abbrev typeGF := refinedcGF
instance typeGF_pre : TypePreG typeGF := { toHeapPreG := inferInstance, toInvGpreS := inferInstance }
abbrev subG_typePreG {GF : BundledGFunctors} [h : HeapPreG GF] [i : InvGpreS GF] : TypePreG GF := { toHeapPreG := h, toInvGpreS := i }
def initial_prog (main : loc) : runtime_expr := to_rtexpr (Call (Val (val_of_loc main)) [])
def initial_heap_state : heap_state := ⟨∅,∅⟩
def initial_state (fns : gmap addr function) : state := ⟨initial_heap_state,fns⟩
def main_type {GF : BundledGFunctors} [TypeG GF] (P : IProp GF) : Unit → FnParams GF :=
  fun _ => ⟨[],P,Unit,fun _ => ⟨ty_of_rty (int i32),iprop(True)⟩⟩
private theorem empty_heap_invariant : heap_state_invariant initial_heap_state := by
  simp only [heap_state_invariant,heap_state_heap_cell_in_range_alloc,heap_state_heap_cell_alloc_alive,
    heap_state_alloc_in_range,heap_state_alloc_disjoint,heap_state_alloc_alive_in_heap,
    initial_heap_state,Lookup.lookup,Std.ExtTreeMap.getElem?_empty,reduceCtorEq,false_implies,forall_const]
  exact ⟨fun _ => trivial,fun _ => trivial,fun _ => trivial,fun _ _ _ _ _ => trivial,fun _ => trivial⟩

private theorem main_wp {GF : BundledGFunctors} [TypeG GF] (main : loc) (P : IProp GF) :
    (main @@ function_ptr (main_type P)).ty_own_val (val_of_loc main) ⊢
      iprop(P -∗ WP (initial_prog main) {{ fun _ => iprop(True) }}) := by
  iintro Hmain HP
  ihave Hcall : typed_call (val_of_loc main)
      ((main @@ function_ptr (main_type P)).ty_own_val (val_of_loc main)) [] []
      (fun _ _ => iprop(True)) $$ [HP]
  · iapply type_call_fnptr
    iintro _
    imodintro; iexists ()
    dsimp only [main_type]
    iframe HP
    isplit
    · rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
    · iintro %_ %_ _; itrivial
  unfold initial_prog
  isimp only [typed_call,typed_val_expr,List.map_nil] at Hcall
  iapply Hcall $$ Hmain [ ] %(fun _ => iprop(True)) [ ]
  · rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
  · iintro %_ %_ _ _; itrivial

/-- adequacy.v:40: `refinedc_adequacy`, whole-program adequacy. Start from the state made of the function table `fns`
and the global allocations `gls` holding `gvs`. If, from ownership of the globals and of the function table's
entries, each thread's main function has a `function_ptr` type at a specification without arguments whose
precondition holds (`Hwp`), then no thread of a configuration reached from the threads' initial programs is stuck.
`RefinedC.Adequacy.function_adequacy` is the statement for one function. -/
theorem refinedc_adequacy (GF : BundledGFunctors) [TypePreG GF]
    (thread_mains : List loc) (fns : gmap addr function) (gls : List loc) (gvs : List val)
    (n : Nat) (t2 : List runtime_expr) (σ2 : state) (κs : List Empty) (hs : heap_state) (σ : state)
    (hnew : alloc_new_blocks initial_heap_state .GlobalAlloc gls gvs hs)
    (hσ : σ = ⟨hs,fns⟩)
    (Hwp : ∀ [TypeG GF],∃ (gl : gmap String loc) (gt : Std.ExtTreeMap String (GlobalType GF)),
      letI : GlobalG GF := ⟨gl,gt⟩
      iprop([∗list] l;v ∈ gls;gvs,heap_mapsto (GF := GF) l 1 v) ⊢
        iprop(FunctionFragments (GF := GF) fns ={⊤}=∗ [∗list] main ∈ thread_mains,
          ∃ P,(main @@ function_ptr (main_type P)).ty_own_val (val_of_loc main) ∗ P))
    (hsteps : (thread_mains.map initial_prog,σ) -<κs>->ₜₚ^[n] (t2,σ2)) :
    ∀ e2 ∈ t2,¬ Stuck e2 σ2 := by
  subst σ
  apply wp_strong_adequacy_gen (GF := GF) (hlc := .hasLC) .NotStuck
    (Hsteps := hsteps) (numLaters := fun _ => 0)
  iintro %Hinv
  imod state_init (initial_state fns) empty_heap_invariant with ⟨%G,Hstate,_,_,_,Hfns⟩
  letI : HeapG GF := G
  letI : HeapPreG GF := G.toHeapPreG
  letI : RefinedCG GF := ⟨Hinv,G⟩
  letI : TypeG GF := ⟨inferInstance⟩
  obtain ⟨gl,gt,hwp⟩ := @Hwp ⟨inferInstance⟩
  letI : GlobalG GF := ⟨gl,gt⟩
  isimp only [state_ctx,initial_state] at Hstate
  icases Hstate with ⟨Hheap,Hf⟩
  imod heap_alloc_new_blocks_upd initial_heap_state hs gls gvs .GlobalAlloc hnew $$ Hheap with ⟨Hheap,Hglobals⟩
  ihave Hglobals := BigSepL2.bigSepL2_mono (Φ := fun _ l v => iprop(heap_mapsto l 1 v ∗ freeable l v.length .GlobalAlloc))
    (Ψ := fun _ l v => heap_mapsto l 1 v) (fun _ _ => sep_elim_left) $$ Hglobals
  isimp only [initial_state] at Hfns
  imod hwp $$ Hglobals Hfns with Hmains
  iexists (fun σ _ _ _ => state_ctx σ), (List.replicate thread_mains.length (fun _ : val => iprop(True))),
    (fun _ => iprop(True)), (fun _ _ _ _ => fupd_intro)
  dsimp only
  imodintro
  isplitl [Hheap Hf]
  · unfold state_ctx; iframe Hheap Hf
  isplitl [Hmains]
  · rw [(BigSepL2.bigSepL2_map_left initial_prog).to_eq]
    rw [(BigSepL2.bigSepL2_replicate_right).to_eq]
    iapply BigSepL.bigSepL_impl $$ Hmains
    iintro !> %i %main %_ ⟨%P,Hmain,HP⟩
    iapply main_wp main P $$ Hmain HP
  · iintro %es %ts %_ %_ %hsafe _ _ _
    iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
    ipureintro
    intro e he
    exact (notStuck_iff e σ2).mp (hsafe e rfl he)

def fn_lists_to_fns (addrs : List addr) (fns : List function) : gmap addr function := list_to_map (addrs.zip fns)
private theorem fn_lists_absent (a : addr) (addrs : List addr) (fns : List function) (ha : a ∉ addrs) :
    (fn_lists_to_fns addrs fns)[a]? = none := by
  induction addrs generalizing fns with
  | nil => simp [fn_lists_to_fns,list_to_map,Iris.Std.PartialMap.ofList]
  | cons b bs ih =>
    cases fns with
    | nil => simp [fn_lists_to_fns,list_to_map,Iris.Std.PartialMap.ofList]
    | cons f fs =>
      have hab : b ≠ a := by intro h; subst b; exact ha (by simp)
      have ht : a ∉ bs := fun h => ha (by simp [h])
      change ((fn_lists_to_fns bs fs).alter b (fun _ => some f))[a]? = none
      rw [Std.ExtTreeMap.getElem?_alter]
      simpa [hab] using ih fs ht

theorem fn_lists_to_fns_cons {GF : BundledGFunctors} [RefinedCG GF] (a : addr) (fn : function)
    (addrs : List addr) (fns : List function) (_hlen : addrs.length = fns.length) (ha : a ∉ addrs) :
    FunctionFragments (GF := GF) (fn_lists_to_fns (a :: addrs) (fn :: fns)) ⊢
      iprop(fntbl_entry (ProvFnPtr,a) fn ∗ FunctionFragments (fn_lists_to_fns addrs fns)) := by
  unfold FunctionFragments
  have he : fn_lists_to_fns (a :: addrs) (fn :: fns) = Iris.Std.PartialMap.insert (fn_lists_to_fns addrs fns) a fn :=
    rfl
  rw [he]
  exact (BigSepM.bigSepM_insert (x := fn) (Φ := fun k f => fntbl_entry (GF := GF) (fn_loc k) f) (m := fn_lists_to_fns addrs fns) (fn_lists_absent a addrs fns ha)).mp
end RefinedC.Typing
