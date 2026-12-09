import RefinedC.Adequacy.Statement

/-! Function-table closure and physical initialization, following RefinedC's
tutorial/adequacy/adequacy.v:97–146 and theories/typing/adequacy.v:52–60.
The installed-frame WP wraps RefinedC.Typing.typed_installed_wp. -/

namespace RefinedC.Adequacy
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Adequacy _root_.Iris Iris.BI Iris.ProofMode

instance fnptrs_persistent {GF : BundledGFunctors} (T : List (FnEntry GF)) (G : RefinedCG GF) :
    Persistent (fnptrs T G) := by
  unfold fnptrs
  dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
  infer_instance

theorem table_closure {GF : BundledGFunctors} (T : List (FnEntry GF))
    (ht : tableTyped T) (σ : state) (hi : tableIn T σ) (G : RefinedCG GF) :
    letI := G; FunctionFragments σ.st_fntbl ⊢ fnptrs T G := by
  letI := G
  letI : TypeG GF := ⟨G⟩
  iintro #Hf
  have hptr : iprop(▷ [∗list] e ∈ T, typed_function e.fn (e.spec.fp G)) ⊢
      iprop(FunctionFragments σ.st_fntbl -∗ fnptrs T G) := by
    iintro Ht #Hf
    unfold fnptrs
    iapply BigSepL.bigSepL_impl $$ [Ht]
    · iapply BigSepL.bigSepL_later.mp $$ Ht
    · iintro !> %i %e %he Ht
      obtain ⟨a, ha, hf⟩ := hi e (List.mem_of_getElem? he)
      dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
      iexists e.fn
      iframe Ht
      isplit; exact pure_intro rfl
      rw [ha]
      unfold FunctionFragments
      iapply BigSepM.bigSepM_lookup hf $$ Hf
  ihave Ht : iprop([∗list] e ∈ T, typed_function e.fn (e.spec.fp G)) $$ []
  · iloeb as IH
    iapply ht G
    iapply hptr $$ IH Hf
  iapply hptr $$ [Ht] Hf
  inext
  iexact Ht

theorem realises_init {GF : BundledGFunctors} [TypePreG GF]
    (T : List (FnEntry GF)) (P : AssertionFamily GF) (σ : state)
    (ht : tableTyped T) (hi : tableIn T σ) (hr : realises T P σ)
    (Hinv : InvGS GF) : letI := Hinv;
    ⊢@{IProp GF} |={⊤}=> ∃ HG : HeapG GF,
      @state_ctx GF HG σ ∗ fnptrs T ⟨Hinv, HG⟩ ∗
      @FunctionFragments GF HG σ.st_fntbl ∗ P ⟨Hinv, HG⟩ := by
  letI := Hinv
  imod state_init σ hr.1 with ⟨%HG, Hstate, Hb, Hm, Ha, #Hf⟩
  let G : RefinedCG GF := ⟨Hinv, HG⟩
  letI := G
  letI : HeapG GF := HG
  letI : HeapPreG GF := HG.toHeapPreG
  ihave #Ht := table_closure T ht σ hi G $$ Hf
  imod hr.2 G $$ [Ht Hb Hm Ha] with ⟨HP, _⟩
  · unfold fragments
    iframe Ht Hb Hm Ha Hf
  imodintro
  iexists HG
  iframe Hstate Ht Hf HP

open Iris.ProgramLogic

theorem installed_wp {GF : BundledGFunctors} (fn : function) (s : FnSpec GF)
    (x : s.A) (T : List (FnEntry GF)) (lsa lsv : List loc) (F : AssertionFamily GF)
    (G : RefinedCG GF)
    (ht : letI := G; letI : TypeG GF := ⟨G⟩; fnptrs T G ⊢ typed_function fn (s.fp G)) :
    letI := G; letI : TypeG GF := ⟨G⟩;
    iprop(fnptrs T G ∗ installedArguments s x fn lsa lsv G ∗ F G) ⊢
      WP (installed (installedFrame fn lsa lsv)) {{ v, iprop(callPost s x v G ∗ F G) }} := by
  letI := G
  letI : TypeG GF := ⟨G⟩
  unfold installedArguments
  iintro ⟨Ht, ⟨Ha, Hv, HP, Hfree⟩, HF⟩
  ihave Hfn := ht $$ Ht
  ihave %hla := BigSepL2.bigSepL2_length $$ Ha
  ihave %hlv := BigSepL2.bigSepL2_length $$ Hv
  iapply wp_mono (Φ := fun v => iprop(F G ∗ callPost s x v G))
  · iintro %v ⟨HF, HP⟩
    iframe HP HF
  · iapply wp_frame_l
    isplitl [HF]
    · iexact HF
    · unfold installed callPost
      have he : (installedFrame fn lsa lsv).rf_fn.f_init = fn.f_init := rfl
      rw [he]
      iapply typed_installed_wp fn (s.fp G) x ⟨lsa, hla⟩ ⟨lsv, hlv⟩ $$ Hfn Ha Hv HP Hfree

end RefinedC.Adequacy
