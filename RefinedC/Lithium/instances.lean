import RefinedC.Lithium.syntax
import RefinedC.Lithium.proof_state  -- the `[instance …]` elaborator (upstream's `Require Import proof_state`)

/-!
FOLLOWED: RefinedC 2e89846b, lithium/instances.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one Coq
file, item by item in the file's order — the default instances for `definitions.v`'s judgments, each rule in
upstream's `:-` form over `syntax.lean` and each `[instance …]` registration through the port's `[instance …]` elaborator at upstream's
cost (`@[reducible] def x := [instance …]` with `attribute [instance 1001 − cost] x`, upstream's `Definition` and
`Existing Instance`; `with FICSyntactic` and `as C` as upstream writes them; a `where` class premise ↦ an
instance-implicit binder). The dictionary: `(n2 ?= n1)%N
is Lt` ↦ `n2 < n1`, `<[i := x]> l` ↦ the port's list insert, `l !! i` ↦ `l[i]?`, `pred <$> ig` ↦ `ig.map Nat.pred`,
`λ i, f (S i)` ↦ `fun i => f (i + 1)`, `{| sep_list_len := n |}` ↦ `⟨n⟩`; `list_subequiv` is `base.lean`'s. Private
declarations are proof tooling (upstream's `big_sepL_insert`, `big_sepL_impl` and `list_subequiv` steps), not items.
-/

universe u

namespace RefinedC.Lithium
open _root_.Iris Iris.BI Iris.BI.BigSepL Iris.ProofMode RefinedC.Caesium

variable {GF : BundledGFunctors}

/-! ## `[find_in_context]` (instances.v:9–14) -/

/-- instances.v:10. Universe note:
`B : Type u`, as `FindDirect`'s `A` and `li.exist`'s binder are — upstream's `B : Type` is cumulative, so its instance
applies to `FindDirect (λ '(existT A (l2, β, ty)), …)` over the sigma `{A : Type & …}` (locked.v:170, the `sl_unlock`
rule), which lives one universe up; at `Type` alone the port's instance would not, and the search on that goal would find
nothing ("Type system got stuck" at `sl_unlock`). -/
theorem find_in_context_direct {B : Type u} (P : B → IProp GF) (T : B → IProp GF) :
    find_in_context (FindDirect P) T :- pattern: x, P x; return T x := by
  liFromSyntaxProof
  unfold find_in_context FindDirect
  exact .rfl

/-- instances.v:13: `[instance @find_in_context_direct with FICSyntactic]` at `| 1`. -/
@[reducible] def find_in_context_direct_inst := [instance find_in_context_direct with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_in_context_direct_inst

/-! ## Simplification (instances.v:16–28) -/

/-- instances.v:17. -/
theorem simplify_hyp_id (M : LiModal GF) (P T : IProp GF) : simplify_hyp P M T :- return T := by
  liFromSyntaxProof
  unfold simplify_hyp
  iintro HT _
  iapply M.li_modal_intro
  iexact HT

/-- instances.v:20: `[instance simplify_hyp_id M P as SimplifyHyp P M None]` at `| 100`. -/
@[reducible] def simplify_hyp_id_inst (M : LiModal GF) (P : IProp GF) := [instance simplify_hyp_id M P as SimplifyHyp P M none]
attribute [instance 1001 - 100, li_instance] simplify_hyp_id_inst

/-- instances.v:24. -/
theorem simplify_goal_id (M : LiModal GF) (P T : IProp GF) : simplify_goal M P T :- exhale P; return T := by
  liFromSyntaxProof
  unfold simplify_goal
  exact M.li_modal_intro _

/-- instances.v:27: `[instance simplify_goal_id M P as SimplifyGoal M P None]` at `| 100`. -/
@[reducible] def simplify_goal_id_inst (M : LiModal GF) (P : IProp GF) := [instance simplify_goal_id M P as SimplifyGoal M P none]
attribute [instance 1001 - 100, li_instance] simplify_goal_id_inst

/-! ## Subsumption (instances.v:30–58) -/

/-- instances.v:32. -/
theorem subsume_id {A : Type} (P : IProp GF) (M : LiModal GF) (T : A → IProp GF) :
    subsume P M (fun _ => P) T :- ∃ x, return T x := by
  liFromSyntaxProof
  unfold subsume
  iintro ⟨%x, HT⟩ HP
  iapply M.li_modal_intro
  iexists x
  iframe

/-- instances.v:35: `[instance @subsume_id]` at `| 1`. -/
@[reducible] def subsume_id_inst := [instance subsume_id]
attribute [instance 1001 - 1, li_instance] subsume_id_inst

/-- Proof tooling (not an item): the two-way split of the `let G := match o1, o2 with …` selection, as the typing
port's `ranked2_elim`. -/
private theorem ranked2_elim (o1 o2 : Option Nat) (G1 G2 J : IProp GF) (h1 : G1 ⊢ J) (h2 : G2 ⊢ J) :
    (match o1, o2 with
      | some n1, some n2 => if n2 < n1 then G2 else G1
      | some _, _ => G1
      | _, _ => G2) ⊢ J := by
  cases o1 <;> cases o2 <;> dsimp only
  · exact h2
  · exact h2
  · exact h1
  · split
    · exact h2
    · exact h1

/-- instances.v:38, with upstream's `let`s and the selection by the optional priorities ("`TCOneIsSome` must be first
here since `[instance …]` reverses the order": the registration takes it last). -/
theorem subsume_simplify {A : Type} (P1 : IProp GF) (M : LiModal GF) (P2 : A → IProp GF) (o1 o2 : Option Nat)
    (T : A → IProp GF) [TCOneIsSome o1 o2] [SH : SimplifyHyp P1 M o1] [SG : ∀ x, SimplifyGoal M (P2 x) o2] :
    let GH := (SH.simplify_hyp_proof iprop(∃ x, P2 x ∗ T x)).i2p_P
    let GG := iprop(P1 -∗ ‖M‖ ∃ x, ((SG x).simplify_goal_proof (T x)).i2p_P)
    let G := match o1, o2 with
      | some n1, some n2 => if n2 < n1 then GG else GH
      | some _, _ => GH
      | _, _ => GG
    subsume P1 M P2 T :- return G := by
  dsimp only
  liFromSyntaxProof
  apply ranked2_elim
  · exact (SH.simplify_hyp_proof _).i2p_proof
  · unfold subsume
    iintro HG HP
    ihave H := HG $$ HP
    iapply M.li_modal_bind
    iframe H
    iintro ⟨%x, Hx⟩
    have hsg := ((SG x).simplify_goal_proof (T x)).i2p_proof
    ihave Hx' := hsg $$ Hx
    isimp only [simplify_goal] at Hx'
    iapply M.li_modal_bind
    iframe Hx'
    iintro Hx''
    iapply M.li_modal_intro
    iexists x
    iexact Hx''

/-- instances.v:57: `[instance @subsume_simplify]` at `| 1000`. -/
@[reducible] def subsume_simplify_inst := [instance subsume_simplify]
attribute [instance 1001 - 1000, li_instance] subsume_simplify_inst

/-! ## `[sep_list]` (instances.v:60–172) -/

/-- instances.v:62; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) sep_list_related_to (A B : Type) (id : SepListId) (ig : B → List Nat) (l : B → List A)
    (f : B → Nat → A → IProp GF) : RelatedTo (fun x : B => sep_list id A (ig x) (l x) (f x)) := ⟨FindSepList id⟩

/-- instances.v:66. -/
theorem find_sep_list (id : SepListId) (T : IProp GF → IProp GF) :
    find_in_context (FindSepList id) T :-
      pattern: (A : Type) (ig : List Nat) (l : List A) (f : Nat → A → IProp GF), sep_list id A ig l f;
      return T (sep_list id A ig l f) := by
  liFromSyntaxProof
  unfold find_in_context FindSepList
  iintro ⟨%A, %ig, %l, %f, H, HT⟩
  iexists (sep_list id A ig l f)
  iframe

/-- instances.v:70: `[instance @find_sep_list with FICSyntactic]` at `| 1`. -/
@[reducible] def find_sep_list_inst := [instance find_sep_list with FICSyntactic]
attribute [instance 1001 - 1, li_instance] find_sep_list_inst

/-- Proof tooling (not an item): two lists of equal length whose elements agree under `g` have the same big separating
conjunction. -/
private theorem bigSepL_agree {A : Type} : ∀ (g : Nat → A → IProp GF) (l1 l2 : List A), l1.length = l2.length →
    (∀ i x y, l1[i]? = some x → l2[i]? = some y → g i x = g i y) →
    ([∗list] i ↦ x ∈ l1, g i x) ⊢ [∗list] i ↦ x ∈ l2, g i x
  | _, [], [], _, _ => .rfl
  | g, x :: l1, y :: l2, hlen, hag => by
    rw [bigSepL_cons.to_eq, bigSepL_cons.to_eq, hag 0 x y rfl rfl]
    exact sep_mono_right (bigSepL_agree (fun i => g (i + 1)) l1 l2 (by simpa using hlen)
      (fun i a b h1 h2 => hag (i + 1) a b (by simpa using h1) (by simpa using h2)))
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _, [], hlen, _ => by simp at hlen

/-- Proof tooling (not an item): `sep_list`'s conjunction over two lists subequivalent on the ignored indices (the
upstream's `big_sepL_impl` steps in `subsume_sep_list_eq`). -/
private theorem sepL_subequiv {A : Type} (f : Nat → A → IProp GF) (ig : List Nat) (l1 l2 : List A)
    (hs : list_subequiv ig l1 l2) :
    ([∗list] i ↦ x ∈ l1, if decide (i ∈ ig) then True else f i x) ⊢
      [∗list] i ↦ x ∈ l2, if decide (i ∈ ig) then True else f i x := by
  refine bigSepL_agree _ l1 l2 (hs 0).1 fun i x y h1 h2 => ?_
  by_cases hi : i ∈ ig
  · simp [hi]
  · rw [(hs i).2 hi] at h1
    rw [h1] at h2
    cases h2
    rfl

/-- Proof tooling (not an item): upstream's `big_sepL_insert` for `sep_list`'s conjunction — at a non-ignored index
holding `x`, `f i x` splits off and the index joins the ignored ones. -/
private theorem sepL_split {A : Type} (f : Nat → A → IProp GF) (ig : List Nat) (l : List A) (i : Nat) (x : A)
    (hx : l[i]? = some x) (hni : i ∉ ig) :
    ([∗list] k ↦ a ∈ l, if decide (k ∈ ig) then True else f k a) ⊣⊢
      f i x ∗ [∗list] k ↦ a ∈ l, if decide (k ∈ i :: ig) then True else f k a := by
  rw [(bigSepL_delete hx).to_eq, ite_eq_right (by simp [hni])]
  refine BiEntails.of_eq (congrArg _ (bigSepL_eq fun {k a} _ => ?_))
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left (show decide (k ∈ k :: ig) = true by simp)]
    exact BiEntails.to_eq ⟨true_intro, by iintro _ %h; exact absurd rfl h⟩
  · rw [(pure_true hk).to_eq, true_imp.to_eq]
    simp [List.mem_cons, hk]

/-- Proof tooling (not an item): `sepL_split` over `l.set i x`, the list upstream's `<[i := x]> l1` is. -/
private theorem sepL_set_split {A : Type} (f : Nat → A → IProp GF) (ig : List Nat) (l : List A) (i : Nat) (x : A)
    (hi : i < l.length) (hni : i ∉ ig) :
    ([∗list] k ↦ a ∈ <[i:=x]> l, if decide (k ∈ ig) then True else f k a) ⊣⊢
      f i x ∗ [∗list] k ↦ a ∈ l, if decide (k ∈ i :: ig) then True else f k a := by
  show ([∗list] k ↦ a ∈ l.set i x, if decide (k ∈ ig) then True else f k a) ⊣⊢ _
  refine (sepL_split f ig (l.set i x) i x (List.getElem?_set_self hi) hni).trans ?_
  refine BiEntails.of_eq (congrArg _ (BiEntails.to_eq ⟨?_, ?_⟩))
  · refine bigSepL_agree _ (l.set i x) l (List.length_set ..) fun k a b h1 h2 => ?_
    by_cases hk : k = i
    · subst hk; simp
    · rw [List.getElem?_set_ne (Ne.symm hk)] at h1
      rw [h1] at h2; cases h2; rfl
  · refine bigSepL_agree _ l (l.set i x) (List.length_set ..).symm fun k a b h1 h2 => ?_
    by_cases hk : k = i
    · subst hk; simp
    · rw [List.getElem?_set_ne (Ne.symm hk)] at h2
      rw [h1] at h2; cases h2; rfl

/-- Proof tooling (not an item): the head of `sep_list`'s conjunction, with the ignored indices shifted
(`pred <$> ig`), when `0` is not ignored. -/
private theorem sepL_cons_shift {A : Type} (f : Nat → A → IProp GF) (ig : List Nat) (x : A) (l : List A)
    (h0 : 0 ∉ ig) :
    ([∗list] k ↦ a ∈ x :: l, if decide (k ∈ ig) then True else f k a) ⊣⊢
      f 0 x ∗ [∗list] k ↦ a ∈ l, if decide (k ∈ ig.map Nat.pred) then True else f (k + 1) a := by
  rw [bigSepL_cons.to_eq, ite_eq_right (by simp [h0])]
  refine BiEntails.of_eq (congrArg _ (bigSepL_eq_of_forall_eq fun {k a} => ?_))
  have hd : decide (k + 1 ∈ ig) = decide (k ∈ ig.map Nat.pred) := decide_eq_decide.mpr (by
    rw [List.mem_map]
    constructor
    · intro h; exact ⟨k + 1, h, rfl⟩
    · rintro ⟨j, hj, hjk⟩
      cases j with
      | zero => exact absurd hj h0
      | succ j => simp at hjk; subst hjk; exact hj)
  rw [hd]

/-- instances.v:73, in upstream's `:-` form over `base.lean`'s `list_subequiv`. -/
theorem subsume_sep_list_eq {B : Type} (M : LiModal GF) (A : Type) (id : SepListId) (ig : List Nat) (l1 : List A)
    (l2 : B → List A) (f : Nat → A → IProp GF) (T : B → IProp GF) :
    subsume (sep_list id A ig l1 f) M (fun x : B => sep_list id A ig (l2 x) f) T :-
      ∃ x, exhale ⌜list_subequiv ig l1 (l2 x)⌝; return T x := by
  liFromSyntaxProof
  unfold subsume sep_list
  iintro ⟨%x, %hs, HT⟩ ⟨%hlen, Hl⟩
  iapply M.li_modal_intro
  iexists x
  dsimp only
  ihave Hl := sepL_subequiv f ig l1 (l2 x) hs $$ Hl
  iframe HT Hl
  exact pure_intro ((hs 0).1 ▸ hlen)

/-- instances.v:98: `[instance @subsume_sep_list_eq]` at `| 1000`. -/
@[reducible] def subsume_sep_list_eq_inst := [instance subsume_sep_list_eq]
attribute [instance 1001 - 1000, li_instance] subsume_sep_list_eq_inst

/-- instances.v:101, with its `where` class premise `CanSolve (i ∈ ig)`. -/
theorem subsume_sep_list_insert_in_ig {B : Type} (M : LiModal GF) (A : Type) (id : SepListId) (ig : List Nat)
    (i : Nat) (x : A) (l1 : List A) (l2 : B → List A) (f : Nat → A → IProp GF) (T : B → IProp GF)
    [h : CanSolve (i ∈ ig)] :
    subsume (sep_list id A ig (<[i:=x]> l1) f) M (fun x : B => sep_list id A ig (l2 x) f) T :-
      return subsume (sep_list id A ig l1 f) M (fun x : B => sep_list id A ig (l2 x) f) T := by
  liFromSyntaxProof
  have hi := h.can_solve_proof
  unfold subsume sep_list
  show _ ⊢ (⌜(l1.set i x).length = _⌝ ∗ _) -∗ _
  iintro Hsub ⟨%hlen, Hl⟩
  iapply Hsub
  ihave Hl := bigSepL_agree _ (l1.set i x) l1 (List.length_set ..) (fun k a b h1 h2 => by
    by_cases hk : k = i
    · subst hk; simp [hi]
    · rw [List.getElem?_set_ne (Ne.symm hk)] at h1
      rw [h1] at h2; cases h2; rfl) $$ Hl
  iframe Hl
  exact pure_intro (by simpa [List.length_set] using hlen)

/-- instances.v:115: `[instance @subsume_sep_list_insert_in_ig]`; cost 1 (the `CanSolve` premise). -/
@[reducible] def subsume_sep_list_insert_in_ig_inst := [instance subsume_sep_list_insert_in_ig]
attribute [instance 1001 - 1, li_instance] subsume_sep_list_insert_in_ig_inst

/-- instances.v:118, with its `where` class premise `CanSolve (i ∉ ig)`. -/
theorem subsume_sep_list_insert_not_in_ig (M : LiModal GF) (A B : Type) (id : SepListId) (ig : List Nat) (i : Nat)
    (x : A) (l1 : List A) (l2 : B → List A) (f : Nat → A → IProp GF) (T : B → IProp GF) [h : CanSolve (i ∉ ig)] :
    subsume (sep_list id A ig (<[i:=x]> l1) f) M (fun x : B => sep_list id A ig (l2 x) f) T :-
      exhale ⌜i < l1.length⌝;
      inhale f i x;
      y ← (sep_list id A (i :: ig) l1 f) :‖M‖> (fun x : B => sep_list id A (i :: ig) (l2 x) f);
      ∃ x2, exhale ⌜(l2 y)[i]? = some x2⌝;
      exhale f i x2;
      return T y := by
  liFromSyntaxProof
  have hni := h.can_solve_proof
  unfold subsume sep_list
  show _ ⊢ (⌜(l1.set i x).length = _⌝ ∗ _) -∗ _
  iintro ⟨%hi, Hsub⟩ ⟨%hlen, Hl⟩
  rw [List.length_set] at hlen
  rw [(sepL_set_split f ig l1 i x hi hni).to_eq]
  icases Hl with ⟨Hx, Hl⟩
  ihave HM := Hsub $$ Hx [Hl]
  · iframe Hl; exact pure_intro hlen
  iapply M.li_modal_bind
  iframe HM
  iintro ⟨%y, ⟨%hlen2, Hl2⟩, %x2, %hx2, Hx2, HT⟩
  iapply M.li_modal_intro
  iexists y
  dsimp only
  rw [(sepL_split f ig (l2 y) i x2 hx2 hni).to_eq]
  iframe HT Hx2 Hl2
  exact pure_intro hlen2

/-- instances.v:139: `[instance @subsume_sep_list_insert_not_in_ig]`; cost 1. -/
@[reducible] def subsume_sep_list_insert_not_in_ig_inst := [instance subsume_sep_list_insert_not_in_ig]
attribute [instance 1001 - 1, li_instance] subsume_sep_list_insert_not_in_ig_inst

/-- instances.v:142. -/
theorem subsume_sep_list_trivial_eq (M : LiModal GF) (A B : Type) (id : SepListId) (ig : List Nat) (l : List A)
    (f : Nat → A → IProp GF) (T : B → IProp GF) :
    subsume (sep_list id A ig l f) M (fun _ : B => sep_list id A ig l f) T :- ∃ x, return T x := by
  liFromSyntaxProof
  unfold subsume
  iintro ⟨%x, HT⟩ H
  iapply M.li_modal_intro
  iexists x
  iframe

/-- instances.v:145: `[instance @subsume_sep_list_trivial_eq]` at `| 5`. -/
@[reducible] def subsume_sep_list_trivial_eq_inst := [instance subsume_sep_list_trivial_eq]
attribute [instance 1001 - 5, li_instance] subsume_sep_list_trivial_eq_inst

/-- instances.v:148. -/
theorem subsume_sep_list_cons (M : LiModal GF) (A B : Type) (id : SepListId) (ig : List Nat) (x1 : A) (l1 : List A)
    (l2 : B → List A) (f : Nat → A → IProp GF) (T : B → IProp GF) :
    subsume (sep_list id A ig (x1 :: l1) f) M (fun y : B => sep_list id A ig (l2 y) f) T :-
      exhale ⌜0 ∉ ig⌝;
      ∀ id', inhale (f 0 x1);
      inhale (sep_list id' A (ig.map Nat.pred) l1 (fun i => f (i + 1)));
      ‖M‖ ∃ y x2 l2', exhale ⌜l2 y = x2 :: l2'⌝;
      exhale (f 0 x2);
      exhale (sep_list id' A (ig.map Nat.pred) l2' (fun i => f (i + 1)));
      return T y := by
  liFromSyntaxProof
  unfold subsume sep_list
  iintro ⟨%h0, Hs⟩ ⟨%hlen, Hl⟩
  rw [(sepL_cons_shift f ig x1 l1 h0).to_eq]
  icases Hl with ⟨Hx, Hl⟩
  ihave HM := Hs $$ %(⟨l1.length⟩ : SepListId) Hx [Hl]
  · iframe Hl; exact pure_intro rfl
  iapply M.li_modal_bind
  iframe HM
  iintro ⟨%y, %x2, %l2', %heq, Hx2, ⟨%hlen2, Hl2⟩, HT⟩
  iapply M.li_modal_intro
  iexists y
  dsimp only
  rw [heq, (sepL_cons_shift f ig x2 l2' h0).to_eq]
  iframe HT Hx2 Hl2
  exact pure_intro (by simp only [List.length_cons] at hlen hlen2 ⊢; omega)

/-- instances.v:171: `[instance @subsume_sep_list_cons]` at `| 40`. -/
@[reducible] def subsume_sep_list_cons_inst := [instance subsume_sep_list_cons]
attribute [instance 1001 - 40, li_instance] subsume_sep_list_cons_inst

end RefinedC.Lithium
