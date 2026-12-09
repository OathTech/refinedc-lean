import RefinedC.Adequacy

/-!
# The adequacy statements, written out

This module checks what the adequacy theorems say: each `example` states a theorem's type with the definitions of
`RefinedC.Adequacy.Statement` and `RefinedC.Adequacy.Boundary` written out, and is closed by the theorem itself or by
`Iff.rfl`. Changing one of those definitions, for instance `FunctionAdequacy := True` or a `Stuck` that never holds,
stops this module building.

The vocabulary the statements bottom out in is the Caesium step relation `CStep`, `to_val`, `fill`, `free_blocks`,
the state interpretation `state_ctx`, the typing judgement `typed_function` and iris-lean's connectives.
`RefinedCTest.Adequacy.Function` and `RefinedCTest.Adequacy.Tutorial` use the theorems on generated proofs.
-/

namespace RefinedCTest.Adequacy.Statements
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Adequacy
open Iris Iris.BI

/-! ## What "safe" means -/

/-- A configuration is stuck when it is not a value and has no step. -/
example (e : runtime_expr) (σ : state) :
    Stuck e σ ↔ (to_val e = none ∧ ¬ ∃ e' σ', CStep e σ e' σ') := Iff.rfl

/-- The matching return of an activation: the frame's `Return` of a value under the caller's context, stepping to
that value with the frame's slots freed. -/
example (μ : Activation) (c c' : Cfg) (v : val) :
    Return μ c c' v ↔
      (c.expr = fill μ.caller (to_rtstmt μ.frame (stmt.Return (Val v))) ∧
        c'.expr = fill μ.caller (of_val v) ∧
        free_blocks c.store.st_heap StackAlloc μ.frame.rf_locs c'.store.st_heap ∧
        c'.store.st_fntbl = c.store.st_fntbl) := Iff.rfl

/-- With no exits, the only boundary is the matching return. -/
example (μ : Activation) (c c' : Cfg) : Boundary noExit μ c c' ↔ ((∃ v, Return μ c c' v) ∨ False) := Iff.rfl

/-- Safety up to the boundary: no configuration reached without crossing the boundary is stuck. -/
example (μ : Activation) (c₀ : Cfg) :
    SafeUntilBoundary noExit μ c₀ ↔ ∀ c, Prefix noExit μ c₀ c → ¬ Stuck c.expr c.store := Iff.rfl

/-- The two ways to extend a prefix: not at all, or by a step that is not the boundary. -/
example (μ : Activation) (c₀ c c' : Cfg) (h : Prefix noExit μ c₀ c) (hs : CStep c.expr c.store c'.expr c'.store)
    (hb : ¬ Boundary noExit μ c c') : Prefix noExit μ c₀ c' := .step h hs hb

example (μ : Activation) (c₀ : Cfg) : Prefix noExit μ c₀ c₀ := .refl

/-! ## The premises and the postcondition's reading -/

section
variable {GF : BundledGFunctors}

example (T : List (FnEntry GF)) :
    tableTyped T ↔ ∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩;
      fnptrs T G ⊢ iprop([∗list] e ∈ T, typed_function e.fn (e.spec.fp G)) := Iff.rfl

example (T : List (FnEntry GF)) (G : RefinedCG GF) :
    fnptrs T G = (letI := G; letI : TypeG GF := ⟨G⟩;
      iprop([∗list] e ∈ T, (e.loc @@ function_ptr (e.spec.fp G)).ty_own_val (val_of_loc e.loc))) := rfl

example (T : List (FnEntry GF)) (σ : state) :
    tableIn T σ ↔ ∀ e ∈ T, ∃ a, e.loc = fn_loc a ∧ σ.st_fntbl !! a = some e.fn := Iff.rfl

example (T : List (FnEntry GF)) (P : AssertionFamily GF) (σ : state) :
    realises T P σ ↔ (heap_state_invariant σ.st_heap ∧
      ∀ G : RefinedCG GF, letI := G; iprop(fnptrs T G ∗ fragments G.heapG σ) ⊢ iprop(|={⊤}=> (P G ∗ True))) :=
  Iff.rfl

example (R : AssertionFamily GF) (σ : state) :
    erase R σ ↔ ∀ ψ : Prop,
      (∀ G : RefinedCG GF, letI := G; iprop(state_ctx σ ∗ R G) ⊢ iprop(|={⊤,∅}=> ⌜ψ⌝)) → ψ := Iff.rfl

example (s : FnSpec GF) (x : s.A) (fn : function) (lsa lsv : List loc) (G : RefinedCG GF) :
    installedArguments s x fn lsa lsv G = (letI := G; letI : TypeG GF := ⟨G⟩;
      iprop(([∗list] l;ty ∈ lsa;(s.fp G x).fp_atys, ty.ty_own .Own l) ∗
        ([∗list] l;p ∈ lsv;fn.f_local_vars, (uninit p.2).ty_own .Own l) ∗ (s.fp G x).fp_Pa ∗
        ([∗list] p ∈ (installedFrame fn lsa lsv).rf_locs, freeable p.1 p.2.ly_size StackAlloc))) := rfl

example (s : FnSpec GF) (x : s.A) (v : val) (G : RefinedCG GF) :
    callPost s x v G = (letI := G; letI : TypeG GF := ⟨G⟩;
      iprop(∃ y, ((s.fp G x).fp_fr y).fr_rty.ty_own_val v ∗ ((s.fp G x).fp_fr y).fr_R)) := rfl

end

/-! ## The four theorems -/

/-- `function_adequacy`, with `FunctionAdequacy` and `callAdequate` written out. -/
example (GF : BundledGFunctors) [TypePreG GF]
    (fn : function) (s : FnSpec GF) (x : s.A) (T : List (FnEntry GF))
    (_ : ∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩; fnptrs T G ⊢ typed_function fn (s.fp G))
    (_ : tableTyped T)
    (K : List lang_ectx) (lsa lsv : List loc) (σ₁ : state)
    (_ : tableIn T σ₁)
    (F : AssertionFamily GF)
    (_ : realises T (fun G => iprop(installedArguments s x fn lsa lsv G ∗ F G)) σ₁) :
    let μ : Activation := ⟨K, installedFrame fn lsa lsv⟩
    let c₁ : Cfg := ⟨fill K (to_rtstmt (installedFrame fn lsa lsv) (Goto (installedFrame fn lsa lsv).rf_fn.f_init)),
      σ₁⟩
    SafeUntilBoundary noExit μ c₁ ∧
    ∀ c c' v, Prefix noExit μ c₁ c → Return μ c c' v →
      erase (fun G => iprop(callPost s x v G ∗ F G)) c'.store := by
  apply function_adequacy <;> assumption

/-- `pending_call_adequacy`, with `PendingCallAdequacy`, `callArguments`, `callExpr` and `callAdequate` written
out. -/
example (GF : BundledGFunctors) [TypePreG GF]
    (fn : function) (s : FnSpec GF) (x : s.A) (f : loc) (vs : List val) (T : List (FnEntry GF))
    (_ : ∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩; fnptrs T G ⊢ typed_function fn (s.fp G))
    (_ : tableTyped T)
    (K : List lang_ectx) (σ : state)
    (_ : ∃ a, f = fn_loc a ∧ σ.st_fntbl !! a = some fn)
    (_ : tableIn T σ)
    (F : AssertionFamily GF)
    (_ : realises T (fun G => letI := G; letI : TypeG GF := ⟨G⟩;
      iprop((([∗list] v;ty ∈ vs;(s.fp G x).fp_atys, ty.ty_own_val v) ∗ (s.fp G x).fp_Pa) ∗ F G)) σ) :
    let call : runtime_expr := to_rtexpr (Call (Val (val_of_loc f)) (vs.map Val))
    ¬ Stuck (fill K call) σ ∧
    ∀ (rf : runtime_function) (σ₁ : state),
      CStep (fill K call) σ (fill K (to_rtstmt rf (Goto rf.rf_fn.f_init))) σ₁ →
      let μ : Activation := ⟨K, rf⟩
      let c₁ : Cfg := ⟨fill K (to_rtstmt rf (Goto rf.rf_fn.f_init)), σ₁⟩
      SafeUntilBoundary noExit μ c₁ ∧
      ∀ c c' v, Prefix noExit μ c₁ c → Return μ c c' v →
        erase (fun G => iprop(callPost s x v G ∗ F G)) c'.store := by
  apply pending_call_adequacy <;> assumption

/-- `int_readout`, with `IntReadout` written out. -/
example (GF : BundledGFunctors) (it : int_type) (n : Int) (v : val) (R : AssertionFamily GF) (σ : state)
    (h : erase (fun G => letI := G; letI : TypeG GF := ⟨G⟩; iprop((n @@ int it).ty_own_val v ∗ R G)) σ) :
    val_to_Z v it = some n :=
  int_readout GF it n v R σ h

/-- `own_readout`, with `OwnReadout` written out. -/
example (GF : BundledGFunctors)
    (ty : (G : RefinedCG GF) → letI := G; letI : TypeG GF := ⟨G⟩; RefinedType GF)
    (P : state → loc → Prop)
    (hP : ∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩;
      ∀ σ l, state_ctx σ ⊢ iprop((ty G).ty_own .Own l -∗ ⌜P σ l⌝))
    (p : loc) (v : val) (R : AssertionFamily GF) (σ : state)
    (h : erase (fun G => letI := G; letI : TypeG GF := ⟨G⟩; iprop((p @@ &own (ty G)).ty_own_val v ∗ R G)) σ) :
    v = val_of_loc p ∧ P σ p :=
  own_readout GF ty P hP p v R σ h

end RefinedCTest.Adequacy.Statements
