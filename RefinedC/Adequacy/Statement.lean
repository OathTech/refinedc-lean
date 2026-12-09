import RefinedC.Typing.CallWP
import RefinedC.Typing.OwnedPointer
import RefinedC.Typing.Adequacy
import RefinedC.Iris.StateInit
import RefinedC.Iris.AdequacyResources
import RefinedC.Adequacy.StoppedContext

/-!
The function-level adequacy theorem, as a proposition (extensions). `FunctionAdequacy` is the statement the adequacy
proof establishes; `PendingCallAdequacy` is its corollary through the call
step; `IntReadout` and `OwnReadout` are the two readout corollaries, proved here.

Everything is over the port's state interpretation (`RefinedC.Iris.state_ctx`), the typing judgement
(`RefinedC.Typing.typed_function`) and the stopped-context boundary (`RefinedC.Adequacy.Prefix`, `Return`). The design
upstream for the premises' shape is RefinedC's whole-program theorem (`typing/adequacy.v`, ported as
`RefinedC.Typing.refinedc_adequacy`, and the table closure of `tutorial/adequacy/adequacy.v`); the function-level form,
the erasure and the frame clause are this project's own.
-/

namespace RefinedC.Adequacy
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Adequacy _root_.Iris Iris.BI Iris.ProofMode

/-- An assertion stated over every ghost-name assignment (`RefinedCG`: the invariant names and the four heap names).
A RefinedC specification is one: its text is uniform in the names; the proof chooses them. -/
abbrev AssertionFamily (GF : BundledGFunctors) := (G : RefinedCG GF) → IProp GF

section Table
variable {GF : BundledGFunctors}

/-- A function specification as `typed_function` takes it: the parameter type and, for every name assignment, the
parameters (argument types, precondition, return type and postcondition). A specification over globals embeds its
`GlobalG` instance here (`letI : GlobalG GF := ⟨gl, gt⟩` inside `fp`), as `refinedc_adequacy`'s `Hwp` does. -/
structure FnSpec (GF : BundledGFunctors) where
  A : Type
  fp : (G : RefinedCG GF) → letI := G; letI : TypeG GF := ⟨G⟩; A → FnParams GF

/-- An entry of the specification table: a function at its location, with its specification. -/
structure FnEntry (GF : BundledGFunctors) where
  loc : loc
  fn : function
  spec : FnSpec GF

/-- The table's function-pointer typings (`typing/function.v`'s `function_ptr`: the table entry and, under a later,
the callee's `typed_function`): what a derivation of a calling function assumes about its callees, in the form
RefinedC's generated lemmas take it (`g ◁ᵥ g @ function_ptr type_of_g -∗ typed_function impl_f type_of_f`). -/
def fnptrs (T : List (FnEntry GF)) (G : RefinedCG GF) : IProp GF :=
  letI := G; letI : TypeG GF := ⟨G⟩
  iprop([∗list] e ∈ T, (e.loc @@ function_ptr (e.spec.fp G)).ty_own_val (val_of_loc e.loc))

/-- The callees' assumption: every entry of the table is typed against its specification under the table's own
pointer typings — the open derivations that RefinedC's adequacy closes by Löb induction
(`tutorial/adequacy/adequacy.v`). A recursive function is an entry of its own table. -/
def tableTyped (T : List (FnEntry GF)) : Prop :=
  ∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩;
    fnptrs T G ⊢ iprop([∗list] e ∈ T, typed_function e.fn (e.spec.fp G))

/-- The table's entries are in `σ`'s function table. -/
def tableIn (T : List (FnEntry GF)) (σ : state) : Prop :=
  ∀ e ∈ T, ∃ a, e.loc = fn_loc a ∧ σ.st_fntbl !! a = some e.fn

end Table

section Erasure
variable {GF : BundledGFunctors}

/-- The complete fragment set of `σ` at the names `G`: every heap cell at full ownership, every allocation's metadata
and liveness, every function-table entry. It is what `RefinedC.Iris.state_init` emits beside the authoritative
`state_ctx σ`; in the ghost-map model it is the largest fragment compatible with that authority. -/
def fragments (G : HeapG GF) (σ : state) : IProp GF :=
  iprop(([∗map] a ↦ hc ∈ σ.st_heap.hs_heap, @byte_at GF G.toByteHeapG G.heap_name a hc) ∗
    @MetaFragments GF G σ.st_heap.hs_allocs ∗ @AliveFragments GF G σ.st_heap.hs_allocs ∗
    @FunctionFragments GF G σ.st_fntbl)

/-- `σ` realises `P` under the table `T`: the heap invariant holds and, for every name assignment, `P` is obtained
from the table's pointer typings and a part of `σ`'s complete fragment set, up to a fancy update. The entry's reading
of a precondition: the proof allocates the ghost state fresh, so a precondition must be rebuilt from the fragments the
state interpretation emits; the table's typings are there because the proof closes them (persistent, by Löb) before it
builds the precondition, and a precondition or frame may mention a callee's typed pointer (`function_ptr` carries the
callee's derivation under a later, which no fragment holds); the fancy update admits what the logic allocates for
free (invariants, credits). -/
def realises (T : List (FnEntry GF)) (P : AssertionFamily GF) (σ : state) : Prop :=
  heap_state_invariant σ.st_heap ∧
  ∀ G : RefinedCG GF, letI := G; iprop(fnptrs T G ∗ fragments G.heapG σ) ⊢ iprop(|={⊤}=> (P G ∗ True))

/-- The erasure of `R` at `σ`: every pure fact that, at every name assignment, the authoritative interpretation of
`σ` and `R` together entail under a fancy update from `⊤` to `∅` is true. The conclusion's reading of a
postcondition; the per-type readouts (`IntReadout`, `OwnReadout`) instantiate the pure fact. The fancy update is what
lets a fact be read through a later (`▷ ⌜φ⌝ ⊢ ◇ ⌜φ⌝`, absorbed by the update) and through an invariant (opened at
`⊤ → ∅`): the port's shared ownership (`&shr`) and `initialized` are invariant-based, and a callee's `function_ptr`
holds its derivation under a later. It is the form iris-lean's adequacy delivers (`wp_strong_adequacy_gen`'s final
obligation is `… ⊢ |={⊤,∅}=> ⌜φ⌝`), so each instance `ψ` is one application of it. -/
def erase (R : AssertionFamily GF) (σ : state) : Prop :=
  ∀ ψ : Prop, (∀ G : RefinedCG GF, letI := G; iprop(state_ctx σ ∗ R G) ⊢ iprop(|={⊤,∅}=> ⌜ψ⌝)) → ψ

end Erasure

section Call
variable {GF : BundledGFunctors}

/-- The arguments' types and the precondition at the pending call, as `typed_call_wp` consumes them. -/
def callArguments (s : FnSpec GF) (x : s.A) (vs : List val) : AssertionFamily GF := fun G =>
  letI := G; letI : TypeG GF := ⟨G⟩
  iprop(([∗list] v;ty ∈ vs;(s.fp G x).fp_atys, ty.ty_own_val v) ∗ (s.fp G x).fp_Pa)

/-- The installed frame's precondition, as `typed_installed_wp` consumes it (the body judgement of
`typing/function.v` once the call rule has allocated the slots): the argument slots `lsa` owned at the arguments'
types, the local slots `lsv` uninitialised at their layouts, the precondition, and every slot of the frame freeable
(the stack allocations the matching return frees). -/
def installedArguments (s : FnSpec GF) (x : s.A) (fn : function) (lsa lsv : List loc) :
    AssertionFamily GF := fun G =>
  letI := G; letI : TypeG GF := ⟨G⟩
  iprop(([∗list] l;ty ∈ lsa;(s.fp G x).fp_atys, ty.ty_own .Own l) ∗
    ([∗list] l;p ∈ lsv;fn.f_local_vars, (uninit p.2).ty_own .Own l) ∗ (s.fp G x).fp_Pa ∗
    ([∗list] p ∈ (installedFrame fn lsa lsv).rf_locs, freeable p.1 p.2.ly_size StackAlloc))

/-- The postcondition at the returned value: `typing/function.v`'s existential — the return type's ownership of `v`
and the ensures clause (`RefinedC.Typing.functionPost`). -/
def callPost (s : FnSpec GF) (x : s.A) (v : val) : AssertionFamily GF := fun G =>
  letI := G; letI : TypeG GF := ⟨G⟩
  functionPost (s.fp G) x v

/-- The call of `f` on the values `vs`, as the port's runtime expression. -/
def callExpr (f : loc) (vs : List val) : runtime_expr :=
  to_rtexpr (Call (Val (val_of_loc f)) (vs.map Val))

/-- The installed frame's entry: what the port's `CallS` step installs for the runtime function `rf` (the code
substituted, the argument and local slots allocated). For `rf = installedFrame fn lsa lsv` this is
`to_rtstmt rf (Goto fn.f_init)`, the expression `typed_installed_wp` gives the WP of, by `rfl`
(`subst_function` keeps `f_init`). -/
def installed (rf : runtime_function) : runtime_expr :=
  to_rtstmt rf (Goto rf.rf_fn.f_init)

/-- The conclusion from one installation `⟨fill K (installed rf), σ₁⟩` of the activation `⟨K, rf⟩`: no
bad configuration on any run before this activation's matching return, and at every matching return — the value `v`,
the state `c'.store` after the frame's slots are freed — the erasure of `Post v`. -/
def callAdequate (K : List lang_ectx) (rf : runtime_function) (σ₁ : state)
    (Post : val → AssertionFamily GF) : Prop :=
  let μ : Activation := ⟨K, rf⟩
  let c₁ : Cfg := ⟨fill K (installed rf), σ₁⟩
  SafeUntilBoundary noExit μ c₁ ∧
  ∀ c c' v, Prefix noExit μ c₁ c → Return μ c c' v → erase (Post v) c'.store

end Call

/-- THE STATEMENT, at the installed frame (the entry the
link consumes). For every resource collection `GF` with the typing preconditions (`TypePreG`, as `refinedc_adequacy`);
for every function `fn` with a specification `s` whose derivation `typed_function fn (s.fp G)` holds under the
pointer typings of a table `T` of callees, each typed against its own specification the same way (`tableTyped`); for
every caller context `K`, argument slots `lsa`, local slots `lsv` and physical state `σ₁` whose
function table holds the table's entries; for every frame `F` such that `σ₁` realises, under the table, the
installed frame's precondition (the slots owned at the arguments' types, the locals uninitialised, the precondition,
the slots freeable) and `F` together: from the installation `⟨fill K (installed (installedFrame fn lsa lsv)), σ₁⟩` no
run reaches a bad configuration before the activation's matching return, and at every matching return with value `v`
and state `σ'`, the erasure of the postcondition at `v` with the frame `F` holds of `σ'`. The continuation after the
boundary is unconstrained (the caller may be stuck). -/
def FunctionAdequacy : Prop :=
  ∀ (GF : BundledGFunctors) [TypePreG GF]
    (fn : function) (s : FnSpec GF) (x : s.A) (T : List (FnEntry GF)),
    (∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩;
      fnptrs T G ⊢ typed_function fn (s.fp G)) →
    tableTyped T →
    ∀ (K : List lang_ectx) (lsa lsv : List loc) (σ₁ : state),
      tableIn T σ₁ →
      ∀ F : AssertionFamily GF,
        realises T (fun G => iprop(installedArguments s x fn lsa lsv G ∗ F G)) σ₁ →
        callAdequate K (installedFrame fn lsa lsv) σ₁ (fun v G => iprop(callPost s x v G ∗ F G))

/-- The pending-call form, the corollary of `FunctionAdequacy` through the call step. For `fn` at `f` in `σ`'s function
table, with the table's entries present, and a frame `F` such that `σ` realises the arguments' types, the
precondition and `F` together: the call of `f` on `vs` under `K` is not bad in `σ`, and for every frame `rf` that
call installs (`CStep` to `fill K (installed rf)`: the `CallS` step, which allocates the slots), the installation is
`callAdequate`. The call's allocation-failure step (`CallFailS`, to `fill K AllocFailed`, which steps to itself) is the
port's OOM outcome, not a bad step and not an installation. -/
def PendingCallAdequacy : Prop :=
  ∀ (GF : BundledGFunctors) [TypePreG GF]
    (fn : function) (s : FnSpec GF) (x : s.A) (f : loc) (vs : List val) (T : List (FnEntry GF)),
    (∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩;
      fnptrs T G ⊢ typed_function fn (s.fp G)) →
    tableTyped T →
    ∀ (K : List lang_ectx) (σ : state),
      (∃ a, f = fn_loc a ∧ σ.st_fntbl !! a = some fn) →
      tableIn T σ →
      ∀ F : AssertionFamily GF,
        realises T (fun G => iprop(callArguments s x vs G ∗ F G)) σ →
        ¬ Stuck (fill K (callExpr f vs)) σ ∧
        ∀ (rf : runtime_function) (σ₁ : state),
          CStep (fill K (callExpr f vs)) σ (fill K (installed rf)) σ₁ →
          callAdequate K rf σ₁ (fun v G => iprop(callPost s x v G ∗ F G))

/-- Readout corollary (int): a value of type `n @ int it` whose erasure holds decodes to `n`. -/
def IntReadout : Prop :=
  ∀ (GF : BundledGFunctors) (it : int_type) (n : Int) (v : val) (R : AssertionFamily GF) (σ : state),
    erase (fun G => letI := G; letI : TypeG GF := ⟨G⟩;
      iprop((n @@ int it).ty_own_val v ∗ R G)) σ →
    val_to_Z v it = some n

/-- Readout corollary (&own): a value of type `p @ &own ty` whose erasure holds is the pointer `p`, and `p`'s pointee
satisfies whatever physical predicate `ty`'s ownership entails under the state interpretation (for `ty := n @ int it`
the pointee holds the bytes of `n`: `RefinedC.Iris.int_readout`). -/
def OwnReadout : Prop :=
  ∀ (GF : BundledGFunctors)
    (ty : (G : RefinedCG GF) → letI := G; letI : TypeG GF := ⟨G⟩; RefinedType GF)
    (P : state → loc → Prop),
    (∀ G : RefinedCG GF, letI := G; letI : TypeG GF := ⟨G⟩;
      ∀ σ l, state_ctx σ ⊢ iprop((ty G).ty_own .Own l -∗ ⌜P σ l⌝)) →
    ∀ (p : loc) (v : val) (R : AssertionFamily GF) (σ : state),
      erase (fun G => letI := G; letI : TypeG GF := ⟨G⟩;
        iprop((p @@ &own (ty G)).ty_own_val v ∗ R G)) σ →
      v = val_of_loc p ∧ P σ p

/-- `int`'s ownership of a value is the pure decoding (`typing/int.v`), read out of the erasure at the fact itself. -/
theorem int_readout : IntReadout := by
  intro GF it n v R σ h
  apply h
  intro G
  letI := G; letI : TypeG GF := ⟨G⟩
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro ⟨_, Hv, _⟩
  iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
  iexact Hv

/-- `&own`'s ownership of a value is the pointer equation with the pointee's ownership (`typing/own.v`); the
hypothesis reads the pointee under the state interpretation. -/
theorem own_readout : OwnReadout := by
  intro GF ty P hP p v R σ h
  apply h
  intro G
  letI := G; letI : TypeG GF := ⟨G⟩
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]
  iintro ⟨Hσ, ⟨%hv, Hp⟩, _⟩
  ihave %hp := hP G σ p $$ Hσ Hp
  iapply fupd_mask_intro_discard Iris.Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨hv, hp⟩

end RefinedC.Adequacy
