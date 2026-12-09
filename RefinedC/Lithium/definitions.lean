import RefinedC.Lithium.base
import RefinedC.Lithium.pure_definitions
import Iris.ProofMode
import Iris.Instances.Lib.FUpd
import Iris.ProgramLogic.WeakestPre

/-!
FOLLOWED: RefinedC 2e89846b, lithium/definitions.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one Coq
file, item by item in the file's order. The dictionary: `Σ : gFunctors` ↦ `GF : BundledGFunctors`, `iProp Σ` ↦
`IProp GF`, `coPset` ↦ `CoPset`, `option N` ↦ `Option Nat`, `Set` ↦ `Type`; record and class names in Lean's
CamelCase; `Proper` laws as pointwise theorems; Iris's proof-mode classes as iris-lean's; a hint mode `-` as
`outParam`; every instance's priority is upstream's own hint cost (`Print HintDb typeclass_instances`: an explicit
`| n` is `n`, an unprioritised instance costs its non-dependent premises) as `(priority := 1001 - cost)`, the base the
upstream's maximum cost (1001 today; re-derived when a later file exceeds it),
cost 0 written `1001 - 0`; on equal priority Lean tries the more specific instance first, then the newer (Coq the newer
first), so each file's audit probes equal-cost pairs of a star-keyed and a specific instance. An instance of one of
iris-lean's proof-mode classes keeps the scale too, but competes with iris-lean's instances, not the port's: where the
scale's value breaks resolution, the counterpart's own priority is taken instead, Lean-forced on its row and named with its
probe (today `into_wand_li_modal_args` alone, at `low`; the rest of the proof-mode glue sits at `1001 - 1`). Upstream exports `lithium/base.v` and
`pure_definitions.v` from here; `base.v` is ported on demand, `pure_definitions.v` item by item (the ledger,
`RefinedC/Lithium/CORRESPONDENCE.md`).
-/

namespace RefinedC.Lithium
open _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std

/-! ## `[LiModality]` (definitions.v:9–134) -/

/-- definitions.v:10: `Structure limodal Σ`. -/
structure LiModal (GF : BundledGFunctors) where
  li_modal : IProp GF → IProp GF
  li_modal_wand (P Q : IProp GF) : iprop(P -∗ Q) ⊢ iprop(li_modal P -∗ li_modal Q)
  li_modal_intro (P : IProp GF) : P ⊢ li_modal P
  li_modal_bind (P Q : IProp GF) : iprop(li_modal P ∗ (P -∗ li_modal Q)) ⊢ li_modal Q

/-- definitions.v:22: `‖ M ‖ Q` is `li_modal M Q` (Coq level 99; `M` and `Q` at level 200, so `Q` extends as far as
it can; `bi_scope`, so `Q` is an Iris proposition: the `iprop` rule). -/
scoped syntax:99 (name := li_modal_notation) "‖" term "‖ " term:min : term
macro_rules
  | `(iprop(‖ $M ‖ $Q)) => ``(LiModal.li_modal $M iprop($Q))
  | `(‖ $M ‖ $Q) => ``(LiModal.li_modal $M $Q)

variable {GF : BundledGFunctors}

/-- definitions.v:25: `Proper ((⊢) ==> (⊢)) (li_modal M)`, pointwise (the dictionary). -/
theorem li_modal_proper_ent (M : LiModal GF) (P Q : IProp GF) (h : P ⊢ Q) : (‖M‖ P) ⊢ ‖M‖ Q := by
  iintro HP
  ihave Hw : P -∗ Q $$ [ ]
  · iintro HP; iapply h $$ HP
  iapply M.li_modal_wand P Q $$ Hw HP

/-- definitions.v:31: `Proper (flip (⊢) ==> flip (⊢)) (li_modal M)`, pointwise. -/
theorem li_modal_proper_ent_flip (M : LiModal GF) (P Q : IProp GF) (h : Q ⊢ P) : (‖M‖ Q) ⊢ ‖M‖ P :=
  li_modal_proper_ent M Q P h

/-- definitions.v:38: `Proper ((⊣⊢) ==> (⊣⊢)) (li_modal M)`, pointwise. -/
theorem li_modal_proper (M : LiModal GF) (P Q : IProp GF) (h : P ⊣⊢ Q) : (‖M‖ P) ⊣⊢ ‖M‖ Q :=
  ⟨li_modal_proper_ent M P Q h.1, li_modal_proper_ent M Q P h.2⟩

/-- definitions.v:45. -/
@[li_instance] instance (priority := 1001 - 0) from_modal_li_modal (M : LiModal GF) (io : InOut) (P : IProp GF) :
    FromModal io modality_id True (‖M‖ P) (‖M‖ P) P where
  from_modal _ := M.li_modal_intro P

/-- definitions.v:49. -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_li_modal (M : LiModal GF) (p : Bool) (io : InOut) (P Q : IProp GF) :
    ElimModal True p io false (‖M‖ P) P (‖M‖ Q) (‖M‖ Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (M.li_modal_bind P Q)

/-- definitions.v:55: priority `| 2`. -/
@[li_instance] instance (priority := 1001 - 2) frame_li_modal (M : LiModal GF) (p : Bool) (R P Q : IProp GF)
    [h : Frame p R P Q] : Frame p R (‖M‖ P) (‖M‖ Q) where
  frame :=
    have hR : □?p R ⊢ Q -∗ ‖M‖ P := wand_intro (h.frame.trans (M.li_modal_intro P))
    sep_comm.1.trans ((sep_mono_right hR).trans (M.li_modal_bind Q P))

/-- definitions.v:60: iris-lean's `FromAssumption` carries Coq's `KnownRFromAssumption` (its `rocq_alias`). -/
@[li_instance] instance (priority := 1001 - 1) from_assumption_li_modal (M : LiModal GF) (p : Bool) (ioP : InOut) (P Q : IProp GF)
    [h : FromAssumption p ioP P Q] : FromAssumption p ioP P (‖M‖ Q) where
  from_assumption := h.from_assumption.trans (M.li_modal_intro Q)

/-- definitions.v:63. -/
@[li_instance] instance (priority := 1001 - 1) from_pure_li_modal (M : LiModal GF) (a : Bool) (P : IProp GF) (io : InOut) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a (‖M‖ P) io φ where
  from_pure := h.from_pure.trans (M.li_modal_intro P)

/-- definitions.v:66. -/
@[li_instance] instance (priority := 1001 - 1) into_wand_li_modal (M : LiModal GF) (p q : Bool) (R P Q : IProp GF) (m : WandMode)
    [h : IntoWand false false R m P Q] : IntoWand p q (‖M‖ R) m (‖M‖ P) (‖M‖ Q) where
  into_wand := by
    have h' : R ⊢ P -∗ Q := h.into_wand
    refine intuitionisticallyIf_elim.trans (Entails.trans ?_ (wand_mono_left intuitionisticallyIf_elim))
    iintro HR HP
    imod HR
    imod HP
    imodintro
    iapply h' $$ HR HP

/-- definitions.v:74 (from iris/proofmode/class_instances_updates.v). -/
@[li_instance] instance (priority := 1001 - 1) into_wand_li_modal_persistent (M : LiModal GF) (p q : Bool) (R P Q : IProp GF) (m : WandMode)
    [h : IntoWand false q R m P Q] : IntoWand p q (‖M‖ R) m P (‖M‖ Q) where
  into_wand := by
    have h' : R ⊢ □?q P -∗ Q := h.into_wand
    refine intuitionisticallyIf_elim.trans ?_
    iintro HR HP
    imod HR
    imodintro
    iapply h' $$ HR HP

set_option synthInstance.checkSynthOrder false in
/-- definitions.v:81: `IntoWand'` for `‖M‖`, iris-lean's `.matching` mode (its encoding of Coq's `IntoWand'`); cost 1.
Lean-forced at iris-lean's `low`, the counterpart's convention for its own `_args` instances (`intoWand_affinely_args`): an
instance of iris-lean's class competes with iris-lean's instances, not with the port's, and at the scale's 1000 it ties
with the generic `intoWand_wand` and, being more specific, is tried first — then every `iapply` of a lemma or hypothesis
concluding in `‖M‖ …` fails (probed: `iapply M.li_modal_intro`, `iapply h` with
`h : A ⊢ ‖M‖ B`, `iapply M.li_modal_bind`; only `iapply HT $$ H` survives; erasing this one instance restores them).
The synthesis-order check is off because it is an instance of an iris-lean proof-mode class in its `.matching` mode: `P`
and `Q` are that class's `semiOutParamIPM` arguments, so Lean's check reads `M`, which occurs in them alone, as a value
the instance never provides ("instance does not provide concrete values for (semi-)out-params"), where the proof mode
poses the goal with `‖M‖ P` given and matches it. iris-lean sets the same option on its own instances of this kind
(`intoWand_forall`, `fromAssumption_forall`: "an instance for an IPM class and thus can create mvars"). -/
@[li_instance] instance (priority := low) into_wand_li_modal_args (M : LiModal GF) (p q : Bool) (s : WandMode.Side)
    (R P Q : IProp GF) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) (‖M‖ P) (‖M‖ Q) where
  into_wand := by
    have h' : □?p R ⊢ P -∗ Q := h.into_wand
    refine Entails.trans ?_ (wand_mono_left intuitionisticallyIf_elim)
    iintro HR HP
    imod HP
    imodintro
    iapply h' $$ HR HP

/-- definitions.v:86. -/
@[li_instance] instance (priority := 1001 - 1) from_sep_li_modal (M : LiModal GF) (P Q1 Q2 : IProp GF) [h : FromSep P Q1 Q2] :
    FromSep (‖M‖ P) (‖M‖ Q1) (‖M‖ Q2) where
  from_sep :=
    have h2 : Q1 ⊢ Q2 -∗ ‖M‖ P := wand_intro (h.from_sep.trans (M.li_modal_intro P))
    have h1 : (‖M‖ Q2) ⊢ Q1 -∗ ‖M‖ P := wand_intro ((sep_mono_right h2).trans (M.li_modal_bind Q2 P))
    (sep_mono_right h1).trans (M.li_modal_bind Q1 P)

/-- definitions.v:89. -/
@[li_instance] instance (priority := 1001 - 1) from_or_li_modal (M : LiModal GF) (P Q1 Q2 : IProp GF) [h : FromOr P Q1 Q2] :
    FromOr (‖M‖ P) (‖M‖ Q1) (‖M‖ Q2) where
  from_or := or_elim (li_modal_proper_ent M _ _ (or_intro_l.trans h.from_or))
    (li_modal_proper_ent M _ _ (or_intro_r.trans h.from_or))

/-- definitions.v:92. -/
@[li_instance] instance (priority := 1001 - 1) into_and_li_modal (M : LiModal GF) (P Q1 Q2 : IProp GF) [h : IntoAnd false P Q1 Q2] :
    IntoAnd false (‖M‖ P) (‖M‖ Q1) (‖M‖ Q2) where
  into_and := by
    have h' : P ⊢ Q1 ∧ Q2 := h.into_and
    exact and_intro (li_modal_proper_ent M _ _ (h'.trans and_elim_l))
      (li_modal_proper_ent M _ _ (h'.trans and_elim_r))

/-- definitions.v:96. -/
@[li_instance] instance (priority := 1001 - 1) from_exist_li_modal (M : LiModal GF) {A : Type} (P : IProp GF) (Φ : A → IProp GF)
    [h : FromExists P Φ] : FromExists (‖M‖ P) (fun a => ‖M‖ Φ a) where
  from_exists := exists_elim fun a => li_modal_proper_ent M _ _ ((exists_intro a).trans h.from_exists)

/-- definitions.v:100. -/
@[li_instance] instance (priority := 1001 - 1) into_forall_li_modal (M : LiModal GF) {A : Type} (P : IProp GF) (Φ : A → IProp GF)
    [h : IntoForall P Φ] : IntoForall (‖M‖ P) (fun a => ‖M‖ Φ a) where
  into_forall := forall_intro fun a => li_modal_proper_ent M _ _ (h.into_forall.trans (forall_elim a))

/-- definitions.v:104. -/
theorem li_modal_mono (M : LiModal GF) (P Q : IProp GF) (h : P ⊢ Q) : (‖M‖ P) ⊢ ‖M‖ Q :=
  li_modal_proper_ent M P Q h

/-- definitions.v:109: `Program Definition lm_id`. -/
def lm_id : LiModal GF where
  li_modal := id
  li_modal_wand _ _ := .rfl
  li_modal_intro _ := .rfl
  li_modal_bind _ _ := wand_elim_right

/-- definitions.v:115: `Notation "-" := lm_id : li_mod_scope`, written where upstream writes it, inside the modality
bars. Lean-forced token: a bare `-` cannot be a term notation (Lean's negation), and Lean has no notation scopes,
so `‖-‖ Q` is the one token. -/
scoped syntax:99 (name := lm_id_notation) "‖-‖ " term:min : term
macro_rules
  | `(iprop(‖-‖ $Q)) => ``(LiModal.li_modal lm_id iprop($Q))
  | `(‖-‖ $Q) => ``(LiModal.li_modal lm_id $Q)

/-- definitions.v:117. -/
theorem lm_id_eq (P : IProp GF) : (‖-‖ P) = P := rfl

/-- definitions.v:120: `Program Definition lm_fupd`; `BiFUpd (iPropI Σ)` is iris-lean's `BIFUpdate (IProp GF)`. -/
def lm_fupd [BIFUpdate (IProp GF)] (E : CoPset) : LiModal GF where
  li_modal := fupd E E
  li_modal_wand P Q := by
    iintro Hw HP
    imod HP
    imodintro
    iapply Hw $$ HP
  li_modal_intro _ := fupd_intro
  li_modal_bind P Q := by
    iintro ⟨HP, Hw⟩
    imod HP
    iapply Hw $$ HP

/-- definitions.v:126: `Notation "={ E }=" := (lm_fupd E) : li_mod_scope`, written inside the modality bars as the
upstream does (`‖={E}=‖ Q`); Lean-forced as `‖-‖` above. -/
scoped syntax:99 (name := lm_fupd_notation) "‖={" term "}=‖ " term:min : term
macro_rules
  | `(iprop(‖={ $E }=‖ $Q)) => ``(LiModal.li_modal (lm_fupd $E) iprop($Q))
  | `(‖={ $E }=‖ $Q) => ``(LiModal.li_modal (lm_fupd $E) $Q)

/-- definitions.v:128. -/
theorem lm_fupd_eq [BIFUpdate (IProp GF)] (E : CoPset) (P : IProp GF) : (‖={E}=‖ P) = iprop(|={E}=> P) := rfl

/-- definitions.v:131: `rewrite lm_fupd_eq. apply _.` -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_fupd_fupd [BIFUpdate (IProp GF)] (E E2 : CoPset) (p : Bool) (io : InOut) (P Q : IProp GF) :
    ElimModal True p io false (‖={E}=‖ P) P iprop(|={E,E2}=> Q) iprop(|={E,E2}=> Q) :=
  inferInstanceAs (ElimModal True p io false iprop(|={E}=> P) P iprop(|={E,E2}=> Q) iprop(|={E,E2}=> Q))

/-- definitions.v:134: `rewrite lm_fupd_eq. apply _.` -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_fupd_wp {hlc : HasLC} {Expr State Obs Val : Type _} [Language Expr State Obs Val]
    [IrisGS_gen hlc Expr GF] (p : Bool) (io : InOut) (s : Stuckness) (E : CoPset) (e : Expr) (P : IProp GF)
    (Φ : Val → IProp GF) :
    ElimModal True p io false (‖={E}=‖ P) P (WP e @ s ; E {{ Φ }}) (WP e @ s ; E {{ Φ }}) :=
  inferInstanceAs (ElimModal True p io false iprop(|={E}=> P) P (WP e @ s ; E {{ Φ }}) (WP e @ s ; E {{ Φ }}))

/-- definitions.v:137: `rewrite lm_fupd_eq. apply _.` -/
@[li_instance] instance (priority := 1001 - 0) elim_fupd_li_modal [BIFUpdate (IProp GF)] (E : CoPset) (p : Bool) (io : InOut) (P Q : IProp GF) :
    ElimModal True p io false iprop(|={E}=> P) P (‖={E}=‖ Q) (‖={E}=‖ Q) :=
  inferInstanceAs (ElimModal True p io false iprop(|={E}=> P) P iprop(|={E}=> Q) iprop(|={E}=> Q))

/-! ## `[iProp_to_Prop]` (definitions.v:142–152) -/

/-- definitions.v:144: `Record iProp_to_Prop P := i2p { i2p_P :> iProp Σ; i2p_proof : i2p_P ⊢ P }`, with
`Arguments i2p {_ _ _} _` (the proposition implicit in the constructor); `#[projections(primitive)]` (line 145) mirrored
by the tag `li_primitive_projections` (`base.lean`). -/
@[li_primitive_projections]
structure IPropToProp (P : IProp GF) where
  i2p ::
  {i2p_P : IProp GF}
  i2p_proof : i2p_P ⊢ P

-- definitions.v:150–152: `i2p`, `i2p_P` and `i2p_proof` are global names in upstream.
export IPropToProp (i2p i2p_P i2p_proof)

/-- definitions.v:145: the `:>` coercion of `i2p_P`. -/
instance i2p_P_coe {P : IProp GF} : CoeOut (IPropToProp P) (IProp GF) := ⟨IPropToProp.i2p_P⟩

/-! ## Checking if a hyp is in the context (definitions.v:154–156) -/

/-- definitions.v:156. -/
class CheckOwnInContext (P : IProp GF) : Prop where
  check_own_in_context : True

/-! ## `[find_in_context]` (definitions.v:158–174) -/

universe u
/-- definitions.v:159. Universe note (identical: a universe parameter is an annotation, not mirrored): `fic_A` carries a
universe parameter where upstream writes `fic_A : Type`, because Coq's `Type` is cumulative and Lean's is not —
`typing/locked.v`'s `type_subsume_lock_token` queries the context on a descriptor over `{A : Type & loc * own_state *
(A → type)}`, a `Type 1` in Lean; every other descriptor sits at `Type`. -/
structure FindInContextInfo (GF : BundledGFunctors) where
  fic_A : Type u
  fic_Prop : fic_A → IProp GF

/-- definitions.v:164. -/
def find_in_context (fic : FindInContextInfo GF) (T : fic.fic_A → IProp GF) : IProp GF :=
  iprop(∃ b, fic.fic_Prop b ∗ T b)

/-- definitions.v:166; hint mode `+ + -` (line 169): `key` is an output. -/
class FindInContext (fic : FindInContextInfo GF) (key : outParam Type) where
  find_in_context_proof (T : fic.fic_A → IProp GF) : IPropToProp (find_in_context fic T)

/-- definitions.v:170. -/
inductive FICSyntactic : Type

/-- definitions.v:173; `Typeclasses Opaque` (line 174): a `def`, which instance search does not unfold. -/
def FindDirect {A : Type u} (P : A → IProp GF) : FindInContextInfo GF := ⟨A, P⟩

/-! ## `[FindHypEqual]` (definitions.v:176–182) -/

/-- definitions.v:181; hint mode `+ + + ! -` (line 182): `P'` an output; Lean has no `!` mode, so `P` is an
ordinary input. -/
class FindHypEqual (key : Type) (Q P : IProp GF) (P' : outParam (IProp GF)) : Prop where
  find_hyp_equal_equal : P = P'

/-! ## `[RelatedTo]` (definitions.v:184–189) -/

/-- definitions.v:185; hint mode `+ + +` (line 188). -/
class RelatedTo {A : Type} (pat : A → IProp GF) where
  rt_fic : FindInContextInfo.{u} GF

/-! ## `[IntroPersistent]` (definitions.v:191–199) -/

/-- definitions.v:193; hint mode `+ + -` (line 196): `P'` an output. -/
class IntroPersistent (P : IProp GF) (P' : outParam (IProp GF)) : Prop where
  ip_persistent : P ⊢ iprop(□ P')

/-- definitions.v:198. -/
@[li_instance] instance (priority := 1001 - 0) intro_persistent_intuit (P : IProp GF) : IntroPersistent iprop(□ P) P := ⟨.rfl⟩

/-! ## Simplification (definitions.v:201–217) -/

/-- definitions.v:206. -/
def simplify_hyp (P : IProp GF) (M : LiModal GF) (T : IProp GF) : IProp GF :=
  iprop(P -∗ ‖M‖ T)

/-- definitions.v:208; hint mode `+ + + -` (line 216): `n` an output. -/
class SimplifyHyp (P : IProp GF) (M : LiModal GF) (n : outParam (Option Nat)) where
  simplify_hyp_proof (T : IProp GF) : IPropToProp (simplify_hyp P M T)

/-- definitions.v:211: `‖M‖ P ∗ T` is `li_modal M (P ∗ T)` (the modality takes the whole conjunction). -/
def simplify_goal (M : LiModal GF) (P : IProp GF) (T : IProp GF) : IProp GF :=
  iprop(‖M‖ P ∗ T)

/-- definitions.v:213; hint mode `+ + ! -` (line 217): `n` an output, `P` an ordinary input (no `!` mode in Lean). -/
class SimplifyGoal (M : LiModal GF) (P : IProp GF) (n : outParam (Option Nat)) where
  simplify_goal_proof (T : IProp GF) : IPropToProp (simplify_goal M P T)

/-! ## Subsumption (definitions.v:219–224) -/

/-- definitions.v:220. -/
def subsume {A : Type} (P1 : IProp GF) (M : LiModal GF) (P2 T : A → IProp GF) : IProp GF :=
  iprop(P1 -∗ ‖M‖ ∃ x, P2 x ∗ T x)

/-- definitions.v:222; hint mode `+ + + + !` (line 224): `P2` an ordinary input (no `!` mode in Lean). -/
class Subsume {A : Type} (P1 : IProp GF) (M : LiModal GF) (P2 : A → IProp GF) where
  subsume_proof (T : A → IProp GF) : IPropToProp (subsume P1 M P2 T)

/-! ## Case distinction (definitions.v:226–231) -/

/-- definitions.v:227. -/
def case_if (P : Prop) (T1 T2 : IProp GF) : IProp GF :=
  iprop((⌜P⌝ -∗ T1) ∧ (⌜¬ P⌝ -∗ T2))

/-- definitions.v:230. -/
def case_destruct {A : Type} (a : A) (T : A → Bool → IProp GF) : IProp GF :=
  iprop(∃ b, T a b)

/-! ## `[LiEntails]` (definitions.v:233–263)

Lean-forced counterpart: iris-lean's proof mode has no `envs` term. Its context is the hypotheses' conjunction
`Δ : IProp GF` (the `IrisHyp`-marked separating conjunction), and `envs_entails Δ Q` is `Δ ⊢ Q`. -/

/-- definitions.v:235; `Typeclasses Opaque` (line 237). -/
class LiEntails (Δ : IProp GF) (M : LiModal GF) (Q : IProp GF) : Prop where
  li_entails : Δ ⊢ ‖M‖ Q

/-- definitions.v:244. -/
def LiEntailsShelved (Δ : IProp GF) (M : LiModal GF) (Q : IProp GF) : Prop :=
  Δ ⊢ ‖M‖ Q

/-- definitions.v:252; `Typeclasses Opaque` (line 254). -/
class LiEntailsShelve (Δ : IProp GF) (M : LiModal GF) (Q : IProp GF) : Prop where
  li_entails_shelve : LiEntails Δ M Q

/-- definitions.v:257. -/
theorem lemma_to_li_entails (P Q : IProp GF) (h : P ⊢ Q) (Δ : IProp GF) (M : LiModal GF)
    (hs : LiEntailsShelve Δ M P) : LiEntails Δ M Q :=
  ⟨hs.li_entails_shelve.li_entails.trans (li_modal_mono M P Q h)⟩

/-! ## `[li_tactic]` (definitions.v:304–325) -/

/-- definitions.v:305; `Typeclasses Opaque` (line 307), `simpl never` (line 308). -/
def li_tactic {A : Type} (t : (A → IProp GF) → IProp GF) (T : A → IProp GF) : IProp GF :=
  t T

/-! definitions.v:308: `Arguments li_tactic : simpl never`. -/
simpl_never li_tactic

/-- definitions.v:311: `[li_vm_compute]`; `simpl never` (line 313), `Typeclasses Opaque` (line 314). -/
def li_vm_compute {A B : Type} (f : A → Option B) (x : A) (T : B → IProp GF) : IProp GF :=
  iprop(∃ y, ⌜f x = some y⌝ ∗ T y)

/-! definitions.v:313: `Arguments li_vm_compute : simpl never`. -/
simpl_never li_vm_compute

/-- definitions.v:316. -/
theorem li_vm_compute_tac {A B : Type} (Δ : IProp GF) (M : LiModal GF) (f : A → Option B) (x : B) (a : A)
    (T : B → IProp GF) (hf : f a = some x) (hs : LiEntailsShelved Δ M (T x)) :
    LiEntails Δ M (li_tactic (li_vm_compute f a) T) := by
  refine ⟨hs.trans (li_modal_mono M _ _ ?_)⟩
  unfold li_tactic li_vm_compute
  iintro HT
  iexists x
  isplit
  · ipureintro
    exact hf
  · iexact HT

/-! ## `[accu]` (definitions.v:327–331) -/

/-- definitions.v:328; `simpl never` (line 330), `Typeclasses Opaque` (line 331). -/
def accu (f : IProp GF → IProp GF) : IProp GF :=
  iprop(∃ P, P ∗ □ f P)

/-! definitions.v:330: `Arguments accu : simpl never`. -/
simpl_never accu

/-! ## Trace (definitions.v:333–334) -/

/-- definitions.v:334. -/
def li_trace {A : Type} (_t : A) (T : IProp GF) : IProp GF := T

/-! ## `[sep_list]` (definitions.v:336–350) -/

/-- definitions.v:340. -/
structure SepListId : Type where
  sep_list_len : Nat

/-- definitions.v:345; `Typeclasses Opaque` (line 347). -/
def sep_list (id : SepListId) (A : Type) (ig : List Nat) (l : List A) (f : Nat → A → IProp GF) : IProp GF :=
  iprop(⌜l.length = id.sep_list_len⌝ ∗ [∗list] i ↦ x ∈ l, if decide (i ∈ ig) then True else f i x)

/-- definitions.v:349; `Typeclasses Opaque` (line 350). -/
def FindSepList (_id : SepListId) : FindInContextInfo GF := ⟨IProp GF, fun P => P⟩

/-! ## The hint registrations of the file (the counterparts in `base.lean`)

Coq's own database `typeclass_instances` (every constant transparent unless opaque; its opaque set in `opacity.lean`),
the file's database `li_entails` (definitions.v:239–242) and its `Hint Mode`s (lines 169–224), one registration per
command. -/

/-! Its opaque set: every class by rule (`LiHintDb.canUnfold`), upstream's `Typeclasses Opaque` definitions — this
file's, `base.v`'s, `lvar.v`'s, the dependencies' — in the generated module `opacity.lean` (`scripts/reports/opaque-set.py`). -/

create_hint_db li_entails discriminated
hint_constants_opaque li_entails
hint_variables_opaque li_entails
hint_projections_opaque li_entails

attribute [li_hint_mode + + -] FindInContext
attribute [li_hint_mode + + + ! -] FindHypEqual
attribute [li_hint_mode + + +] RelatedTo
attribute [li_hint_mode + + -] IntroPersistent
attribute [li_hint_mode + + + -] SimplifyHyp
attribute [li_hint_mode + + ! -] SimplifyGoal
attribute [li_hint_mode + + + + !] Subsume

open Lean Elab Meta Tactic in
/-- definitions.v:255: `Hint Extern 1 (LiEntailsShelve ?Σ ?Δ ?M ?Q) => (change (LiEntailsShelved Σ Δ M Q); shelve) :
li_entails`. Lean-forced: upstream's `LiEntailsShelve` and `LiEntails` are definitional singleton classes, so its
`change` is a δ-step; the port's are structures, so the two constructors are applied first (the same goal underneath,
`Δ ⊢ ‖M‖ Q`), then the δ-`change` to `LiEntailsShelved` and the shelve (the goal leaves the list, its metavariable
natural, for `unshelve_li_entails`); single-success. -/
@[li_hint_extern 1 (LiEntailsShelve _ _ _) : li_entails, li_extern_single_success]
def li_entails_shelve_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``LiEntailsShelve 4 do liNoMatch m!"li_entails_shelve_hint: the goal is not `LiEntailsShelve _ _ _`"
  let g ← getMainGoal
  let [g] ← g.apply (← mkConstWithFreshMVarLevels ``LiEntailsShelve.mk) | throwError "li_entails_shelve_hint: one goal expected"
  let [g] ← g.apply (← mkConstWithFreshMVarLevels ``LiEntails.mk) | throwError "li_entails_shelve_hint: one goal expected"
  let g ← liChangeTarget g (mkAppN (mkConst ``LiEntailsShelved (t.getAppFn.constLevels!)) (t.getAppArgs))
  g.setKind .natural
  replaceMainGoal []

end RefinedC.Lithium
