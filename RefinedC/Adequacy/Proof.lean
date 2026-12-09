import RefinedC.Adequacy.Resources

/-! The proofs of `FunctionAdequacy` and `PendingCallAdequacy` (`Statement.lean`).

`isolated_observation` runs iris-lean's `wp_strong_adequacy_gen` on one finite execution of a single thread and reads
one pure fact off its last configuration; `isolated_adequacy` applies it once for safety and once for each fact of
the erasure. `function_adequacy` instantiates it at the installed frame's weakest precondition (`installed_wp`) and
projects a run under the caller's context onto a run of the frame alone (`StoppedContext.lean`).
`pending_call_adequacy` does the same at the call's weakest precondition (`call_wp`, over
`RefinedC.Typing.typed_call_wp`) and prepends the installation step to every run of the frame. Both hold for any
resource collection with `TypePreG`; neither has a termination premise. -/

namespace RefinedC.Adequacy
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Adequacy _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open Language.Notation

/-- A run of the port's contextual step relation is a run of iris-lean's thread-pool relation with one thread. -/
theorem steps_iris {c0 c : Cfg} (h : Steps c0 c) :
    ([c0.expr], c0.store) -·->ₜₚ* ([c.expr], c.store) := by
  induction h with
  | refl => exact .refl
  | step _ hs ih =>
    exact ih.tail ⟨[], Language.Step.of_primStep
      ((primStep_iff _ _ _ _ _ _).mpr ⟨rfl, rfl, hs⟩) (t₁ := []) (t₂ := [])⟩

/-- Extract one pure observation from an arbitrary finite isolated execution.
The final update is exactly the mask change admitted by `erase`. -/
theorem isolated_observation {GF : BundledGFunctors} [TypePreG GF]
    (e : runtime_expr) (σ : state) (Pre : AssertionFamily GF)
    (Post : val → AssertionFamily GF)
    (hinit : ∀ Hinv : InvGS GF, letI := Hinv;
      ⊢@{IProp GF} |={⊤}=> ∃ HG : HeapG GF, @state_ctx GF HG σ ∗ Pre ⟨Hinv, HG⟩)
    (hwp : ∀ G : RefinedCG GF, letI := G; Pre G ⊢ WP e {{ v, Post v G }})
    (c : Cfg) (hpath : Steps ⟨e, σ⟩ c) (ψ : Prop)
    (hread : ∀ G : RefinedCG GF, letI := G;
      ¬ Stuck c.expr c.store →
      iprop(state_ctx c.store ∗ (to_val c.expr).elim iprop(True) (fun v => Post v G)) ⊢
        iprop(|={⊤,∅}=> ⌜ψ⌝)) : ψ := by
  obtain ⟨k, κs, hsteps⟩ := (Language.erasedStep_nSteps _ _).mp (steps_iris hpath)
  apply wp_strong_adequacy_gen (GF := GF) (hlc := .hasLC) .NotStuck
    (Hsteps := hsteps) (numLaters := fun _ => 0)
  iintro %Hinv
  imod hinit Hinv with ⟨%HG, Hstate, Hpre⟩
  let G : RefinedCG GF := ⟨Hinv, HG⟩
  letI : RefinedCG GF := G
  letI : HeapG GF := HG
  letI : HeapPreG GF := HG.toHeapPreG
  let Φ : val → IProp GF := fun v => Post v G
  iexists (fun σ _ _ _ => state_ctx σ), [Φ], (fun _ => iprop(True)),
    (fun _ _ _ _ => fupd_intro)
  dsimp only
  imodintro
  isplitl [Hstate]
  · iexact Hstate
  isplitl [Hpre]
  · iapply BigSepL2.bigSepL2_cons.mpr
    isplitl [Hpre]
    · iapply hwp G $$ Hpre
    · iapply BigSepL2.bigSepL2_nil.mpr; itrivial
  iintro %es %ts %heq %hlen %hns Hstate Hpost _
  have hes : es = [c.expr] ∧ ts = [] := by
    cases es with
    | nil => cases hlen
    | cons e es =>
      have he : e = c.expr ∧ es = [] ∧ ts = [] := by
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨heq.1.symm, (List.append_eq_nil_iff.mp heq.2.symm).1,
          (List.append_eq_nil_iff.mp heq.2.symm).2⟩
      rcases he with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  rcases hes with ⟨rfl, rfl⟩
  have hsafe := (notStuck_iff c.expr c.store).mp (hns c.expr rfl (by simp))
  icases BigSepL2.bigSepL2_cons.mp $$ Hpost with ⟨Hpost, _⟩
  iapply hread G hsafe $$ [Hstate Hpost]
  iframe Hstate Hpost

/-- Apply the observation lemma separately to safety and to each pure fact in
the erasure schema, allocating ghost names anew for each application. -/
theorem isolated_adequacy {GF : BundledGFunctors} [TypePreG GF]
    (e : runtime_expr) (σ : state) (Pre : AssertionFamily GF)
    (Post : val → AssertionFamily GF)
    (hinit : ∀ Hinv : InvGS GF, letI := Hinv;
      ⊢@{IProp GF} |={⊤}=> ∃ HG : HeapG GF, @state_ctx GF HG σ ∗ Pre ⟨Hinv, HG⟩)
    (hwp : ∀ G : RefinedCG GF, letI := G; Pre G ⊢ WP e {{ v, Post v G }})
    (c : Cfg) (hpath : Steps ⟨e, σ⟩ c) :
    ¬ Stuck c.expr c.store ∧ ∀ v, to_val c.expr = some v → erase (Post v) c.store := by
  constructor
  · apply isolated_observation e σ Pre Post hinit hwp c hpath
    intro G hsafe
    letI := G
    iintro _
    iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
    exact pure_intro hsafe
  · intro v hv ψ hread
    apply isolated_observation e σ Pre Post hinit hwp c hpath ψ
    intro G _
    rw [hv]
    exact hread G

/-- Realization implies erasure when the table is physically present and typed. -/
theorem realises_erase {GF : BundledGFunctors} [TypePreG GF]
    (T : List (FnEntry GF)) (P : AssertionFamily GF) (σ : state)
    (ht : tableTyped T) (hi : tableIn T σ) (hr : realises T P σ) : erase P σ := by
  have hinit (Hinv : InvGS GF) : letI := Hinv;
      ⊢@{IProp GF} |={⊤}=> ∃ HG : HeapG GF, @state_ctx GF HG σ ∗ P ⟨Hinv, HG⟩ := by
    letI := Hinv
    imod realises_init T P σ ht hi hr Hinv with ⟨%HG, Hσ, _, _, HP⟩
    imodintro
    iexists HG
    iframe Hσ HP
  have hwp (G : RefinedCG GF) : letI := G;
      P G ⊢ WP (of_val []) {{ fun _ => P G }} := by
    letI := G
    exact wp_value' (Expr := runtime_expr) (GF := GF) (v := ([] : val)) (Φ := fun _ => P G)
  exact (isolated_adequacy (of_val []) σ P (fun _ => P) hinit hwp ⟨of_val [], σ⟩ .refl).2 [] rfl

/-- Adequacy of an installed frame, with the caller stopped at its matching return: the proof of `FunctionAdequacy`
(`Statement.lean` reads the statement out). To use it, give a function's `typed_function` theorem and a physical
state that realises its precondition; `RefinedCTest/Adequacy/Function.lean` does so for a generated proof. -/
theorem function_adequacy : FunctionAdequacy := by
  intro GF _ fn s x T htyped ht K lsa lsv σ hi F hr
  let Pre : AssertionFamily GF := fun G =>
    iprop(fnptrs T G ∗ installedArguments s x fn lsa lsv G ∗ F G)
  have hinit (Hinv : InvGS GF) : letI := Hinv;
      ⊢@{IProp GF} |={⊤}=> ∃ HG : HeapG GF, @state_ctx GF HG σ ∗ Pre ⟨Hinv, HG⟩ := by
    letI := Hinv
    imod realises_init T _ σ ht hi hr Hinv with ⟨%HG, Hσ, Ht, _, HP⟩
    imodintro
    iexists HG
    unfold Pre
    iframe Hσ Ht HP
  have hwp (G : RefinedCG GF) : letI := G;
      Pre G ⊢ WP (installed (installedFrame fn lsa lsv)) {{ v, iprop(callPost s x v G ∗ F G) }} :=
    installed_wp fn s x T lsa lsv F G (htyped G)
  have had := isolated_adequacy _ σ Pre (fun v G => iprop(callPost s x v G ∗ F G)) hinit hwp
  let μ : Activation := ⟨K, installedFrame fn lsa lsv⟩
  constructor
  · exact safe_until_boundary_of_isolated μ (RTGoto fn.f_init) σ (fun c hp => (had c hp).1)
  · intro c c' v hp hr
    exact (had _ (return_project μ (RTGoto fn.f_init) σ hp hr)).2 v (to_of_val v)

/-- The existing whole-call WP with a table-derived function typing and frame. -/
theorem call_wp {GF : BundledGFunctors} (fn : function) (s : FnSpec GF)
    (x : s.A) (T : List (FnEntry GF)) (f : loc) (vs : List val) (F : AssertionFamily GF)
    (G : RefinedCG GF)
    (ht : letI := G; letI : TypeG GF := ⟨G⟩; fnptrs T G ⊢ typed_function fn (s.fp G)) :
    letI := G; letI : TypeG GF := ⟨G⟩;
    iprop(fnptrs T G ∗ fntbl_entry f fn ∗ callArguments s x vs G ∗ F G) ⊢
      WP (callExpr f vs) {{ v, iprop(callPost s x v G ∗ F G) }} := by
  letI := G
  letI : TypeG GF := ⟨G⟩
  unfold callArguments
  iintro ⟨Ht, Hf, ⟨Ha, HP⟩, HF⟩
  ihave Hfn := ht $$ Ht
  iapply wp_mono (Φ := fun v => iprop(F G ∗ callPost s x v G))
  · iintro %v ⟨HF, HP⟩
    iframe HP HF
  · iapply wp_frame_l
    isplitl [HF]
    · iexact HF
    · unfold callExpr callPost
      iapply typed_call_wp fn (s.fp G) x f vs $$ Hfn Hf Ha HP

/-- Adequacy at a pending call. The call WP covers allocation; each actual
installation step is prepended to the selected frame's projected execution. -/
theorem pending_call_adequacy : PendingCallAdequacy := by
  intro GF _ fn s x f vs T htyped ht K σ hf hi F hr
  let Pre : AssertionFamily GF := fun G => letI := G;
    iprop(fnptrs T G ∗ fntbl_entry f fn ∗ callArguments s x vs G ∗ F G)
  have hinit (Hinv : InvGS GF) : letI := Hinv;
      ⊢@{IProp GF} |={⊤}=> ∃ HG : HeapG GF, @state_ctx GF HG σ ∗ Pre ⟨Hinv, HG⟩ := by
    letI := Hinv
    imod realises_init T _ σ ht hi hr Hinv with ⟨%HG, Hσ, Ht, Hf, HP⟩
    letI : HeapG GF := HG
    letI : RefinedCG GF := ⟨Hinv, HG⟩
    obtain ⟨a, rfl, ha⟩ := hf
    unfold FunctionFragments
    ihave Hf := BigSepM.bigSepM_lookup ha $$ Hf
    imodintro
    iexists HG
    unfold Pre
    iframe Hσ Ht Hf HP
  have hwp (G : RefinedCG GF) : letI := G;
      Pre G ⊢ WP (callExpr f vs) {{ v, iprop(callPost s x v G ∗ F G) }} :=
    call_wp fn s x T f vs F G (htyped G)
  have had := isolated_adequacy _ σ Pre (fun v G => iprop(callPost s x v G ∗ F G)) hinit hwp
  have hnv : to_val (callExpr f vs) = none := by simp [callExpr, to_rtexpr, to_val]
  constructor
  · have hs := (notStuck_iff_not_bad _ _).mpr (had ⟨callExpr f vs, σ⟩ .refl).1
    rcases hs with ⟨v, hv⟩ | ⟨e', σ', hs⟩
    · rw [hnv] at hv; cases hv
    · exact step_not_bad (hs.context K)
  · intro rf σ₁ hs
    obtain ⟨e', he, hs⟩ := step_in_context K (e := callExpr f vs) hnv hs
    have he' : installed rf = e' := fill_injective K he
    subst e'
    have hpath (c : Cfg) (hp : Steps ⟨installed rf, σ₁⟩ c) :
        Steps ⟨callExpr f vs, σ⟩ c := by
      induction hp with
      | refl => exact Steps.refl.step hs
      | step _ hs ih => exact ih.step hs
    let μ : Activation := ⟨K, rf⟩
    constructor
    · exact safe_until_boundary_of_isolated μ (RTGoto rf.rf_fn.f_init) σ₁
        (fun c hp => (had c (hpath c hp)).1)
    · intro c c' v hp hr
      exact (had _ (hpath _ (return_project μ (RTGoto rf.rf_fn.f_init) σ₁ hp hr))).2 v (to_of_val v)

end RefinedC.Adequacy
