import RefinedC
import proofs.tree.tree_accessors.generated_code
import proofs.tree.tree_accessors.generated_spec
import proofs.tree.tree_accessors.doc_repr
/-! The body proofs of the three element accessors: the automation run by hand between the points where
the document has to be opened and closed. The loop invariant is here, not in the C source. -/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open proofs.tree.tree_accessors.generated_code proofs.tree.tree_accessors.generated_spec
open proofs.client.count_items.xml_contract proofs.client.count_items.xml_rules proofs.client.count_items.xml_facts
open proofs.tree.tree_accessors.doc_repr
namespace proofs.tree.tree_accessors.accessor_proofs

theorem type_xmlDocGetRootElement_body {GF : BundledGFunctors} [TypeG GF] [XmlGlobals GF] :
    ⊢ typed_function (GF := GF) impl_xmlDocGetRootElement type_of_xmlDocGetRootElement := by
  start_function "xmlDocGetRootElement" ([d m]) => arg_doc local_ret
  prepare_parameters (d m)
  split_blocks ((
    <[ "#2" := iprop(
      ∃ suf : List Node,
      arg_doc ◁ₗ (d @@ (&own (place d))) ∗
      d ◁ₗ docStructTy d (headAddr m.children) ∗
      forestOwn d m.children ∗
      local_ret ◁ₗ ((headAddr suf) @@ (optionalO (fun a => a @@ (&shr (xmlNodeTok (d)))) (null))) ∗
      ⌜∀ n rest, suf = n :: rest → Occurs n rest m.children⌝ ∗
      ⌜m.children.find? (fun x => decide (x.kind = NodeKind.element)) = suf.find? (fun x => decide (x.kind = NodeKind.element))⌝
    )]> ∅) : gmap label (IProp GF)) (([] : List Prop))
  · repeat liRStep
  · repeat liRStep
    case a => repeat liRStep
    li_unfold_lets_in_context
    obtain ⟨rest, hsuf⟩ : ∃ rest, suf = x'_1 :: rest := by
      cases suf with
      | nil => simp at H_2
      | cons n rest => simp at H_2; exact ⟨rest, by rw [H_2]⟩
    have hocc := H x'_1 rest hsuf
    irename : forestOwn d m.children => Hf
    ihave ⟨Hn, Hclose⟩ := forest_acc d hocc $$ Hf
    repeat liRStep
    case h2 =>
      -- not an element: move to the next sibling, give the node back, re-establish the invariant
      repeat liRStep
      li_unfold_lets_in_context
      irename : (x'_1.addr ◁ₗ nodeTy d x'_1.kind (childField x'_1) (headAddr rest)) => Hn
      ihave Hf := Hclose $$ Hn
      have hk : x'_1.kind ≠ NodeKind.element := fun h => H_9 (kindCode_eq_one.mpr h)
      have hocc' : ∀ (n : Node) (r : List Node), rest = n :: r → Occurs n r m.children :=
        fun n r h => occurs_next (h ▸ hocc)
      have hfind : m.children.find? (fun x => decide (x.kind = NodeKind.element)) =
          rest.find? (fun x => decide (x.kind = NodeKind.element)) := by
        rw [H_1]; simp [hk]
      liInst (fun x => x.1ₗ = rest)
      repeat liRStep
    -- an element: give the node back and return it
    li_unfold_lets_in_context
    irename : (x'_1.addr ◁ₗ nodeTy d x'_1.kind (childField x'_1) (headAddr rest)) => Hn
    ihave Hf := Hclose $$ Hn
    have hk : x'_1.kind = NodeKind.element := kindCode_eq_one.mp H_9
    have hfind : m.children.find? (fun x => decide (x.kind = NodeKind.element)) = some x'_1 := by
      rw [H_1]; simp [hk]
    liInst (fun x => x.1ₗ = x'_1)
    repeat liRStep
  Unshelve
  liAllGoals (unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; liTry solve_goal; unsolved_sidecond_hook)
  liAllGoals (first
    | (apply occurs_head; assumption)
    | (apply headAddr_some; assumption)
    | (apply root_exit <;> assumption))

theorem type_xmlFirstElementChild_body {GF : BundledGFunctors} [TypeG GF] [XmlGlobals GF] :
    ⊢ typed_function (GF := GF) impl_xmlFirstElementChild type_of_xmlFirstElementChild := by
  start_function "xmlFirstElementChild" ([[d m] o]) => arg_parent local_cur
  prepare_parameters (d m o)
  -- the node a non-NULL handle refers to, named before the blocks are split so that their invariants can mention it
  obtain ⟨n, after, hn⟩ : ∃ (n : Node) (after : List Node),
      ∀ a, o = some a → m.Has o → Occurs n after m.children ∧ n.addr = a := by
    cases o with
    | none => exact ⟨default, [], fun a h => nomatch h⟩
    | some a =>
      by_cases hh : m.Has (some a)
      · obtain ⟨n, after, h1, h2⟩ := has_occurs hh
        exact ⟨n, after, fun b hb _ => by cases hb; exact ⟨h1, h2⟩⟩
      · exact ⟨default, [], fun _ _ h => absurd h hh⟩
  split_blocks ((
    -- where the five `switch` cases meet, before `cur = parent->children`: the parent node is borrowed
    <[ "#13" := iprop(
      arg_parent ◁ₗ (o @@ (optionalO (fun a => a @@ (&shr (xmlNodeTok (d)))) (null))) ∗
      local_cur ◁ₗ null ∗
      d ◁ₗ docStructTy d (headAddr m.children) ∗
      n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) ∗
      (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) -∗ forestOwn d m.children) ∗
      ⌜Occurs n after m.children⌝ ∗ ⌜o = some n.addr⌝ ∗ ⌜Doc.hasElementChildren n.kind = true⌝
    )]>
    -- the loop head
    <[ "#3" := iprop(
      ∃ suf : List Node,
      arg_parent ◁ₗ (o @@ (optionalO (fun a => a @@ (&shr (xmlNodeTok (d)))) (null))) ∗
      d ◁ₗ docStructTy d (headAddr m.children) ∗
      forestOwn d m.children ∗
      local_cur ◁ₗ ((headAddr suf) @@ (optionalO (fun a => a @@ (&shr (xmlNodeTok (d)))) (null))) ∗
      ⌜∀ n rest, suf = n :: rest → Occurs n rest m.children⌝ ∗
      ⌜m.firstElementChild o = Node.firstElement suf⌝
    )]> ∅) : gmap label (IProp GF)) (([] : List Prop))
  · repeat liRStep
    case h.none => repeat liRStep
    li_unfold_lets_in_context
    obtain ⟨hocc, rfl⟩ := hn _ rfl ‹m.Has (some _)›
    irename : forestOwn d m.children => Hf
    ihave ⟨Hn, Hclose⟩ := forest_acc d hocc $$ Hf
    iterate 6 (all_goals (repeat liRStep))
    -- what is left is the `default` case: give the node back and return NULL
    li_unfold_lets_in_context
    irename : (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after)) => Hn
    ihave Hf := Hclose $$ Hn
    repeat liRStep
  · -- the five cases, joined: read `parent->children`, give the node back, enter the loop on its children
    repeat liRStep
    li_unfold_lets_in_context
    irename : (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after)) => Hn
    irename : (iprop(n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) -∗ forestOwn d m.children) : IProp GF) => Hclose
    ihave Hf := Hclose $$ Hn
    have hocc := ‹Occurs n after m.children›
    have hch : ∀ (x : Node) (r : List Node), n.children = x :: r → Occurs x r m.children :=
      fun x r h => hocc.child (occurs_head h)
    have hfc := firstElementChild_of_occurs hocc
    simp only [‹Doc.hasElementChildren n.kind = true›, ite_true, Doc.firstElementChild] at hfc
    liInst (fun x => x.1ₗ = n.children)
    repeat liRStep
  · repeat liRStep
    case a => repeat liRStep
    li_unfold_lets_in_context
    obtain ⟨rest, hsuf⟩ := cons_of_head? ‹suf.head? = some _›
    subst hsuf
    have hocc := ‹∀ (n : Node) (r : List Node), x'_1 :: rest = n :: r → Occurs n r m.children› x'_1 rest rfl
    irename : forestOwn d m.children => Hf
    ihave ⟨Hn, Hclose⟩ := forest_acc d hocc $$ Hf
    repeat liRStep
    case h2 =>
      -- not an element: move to the next sibling, give the node back, re-establish the invariant
      repeat liRStep
      li_unfold_lets_in_context
      irename : (x'_1.addr ◁ₗ nodeTy d x'_1.kind (childField x'_1) (headAddr rest)) => Hn
      ihave Hf := Hclose $$ Hn
      have hk : x'_1.kind ≠ NodeKind.element := fun h => ‹¬kindCode x'_1.kind = 1› (kindCode_eq_one.mpr h)
      have hocc' : ∀ (n : Node) (r : List Node), rest = n :: r → Occurs n r m.children :=
        fun n r h => occurs_next (h ▸ hocc)
      have hfe : m.firstElementChild o = Node.firstElement rest := by
        rw [‹m.firstElementChild o = _›, firstElement_cons_other hk]
      liInst (fun x => x.1ₗ = rest)
      repeat liRStep
    -- an element: give the node back and return it
    li_unfold_lets_in_context
    irename : (x'_1.addr ◁ₗ nodeTy d x'_1.kind (childField x'_1) (headAddr rest)) => Hn
    ihave Hf := Hclose $$ Hn
    have hk : x'_1.kind = NodeKind.element := kindCode_eq_one.mp ‹kindCode x'_1.kind = 1›
    have hres : m.firstElementChild o = some x'_1.addr := by
      rw [‹m.firstElementChild o = _›, firstElement_cons_element hk]
    repeat liRStep
  Unshelve
  liAllGoals unshelve_sidecond
  liAllGoals (try (exact hasElementChildren_of_code ‹kindCode n.kind = _› (by decide)))
  liAllGoals (try (exact childField_of_hasElementChildren ‹Doc.hasElementChildren n.kind = true›))
  liAllGoals (try (exact ⟨_, rfl⟩))
  liAllGoals (try (apply headAddr_some; assumption))
  liAllGoals (try (apply firstElement_exit <;> assumption))
  liAllGoals (try (
    have h := firstElementChild_of_occurs ‹Occurs n after m.children›
    have hk := hasElementChildren_false ‹kindCode n.kind ≠ 1› ‹kindCode n.kind ≠ 9› ‹kindCode n.kind ≠ 11› ‹kindCode n.kind ≠ 13› ‹kindCode n.kind ≠ 17›
    simpa [Doc.firstElementChild, hk] using h))

theorem type_xmlNextElementSibling_body {GF : BundledGFunctors} [TypeG GF] [XmlGlobals GF] :
    ⊢ typed_function (GF := GF) impl_xmlNextElementSibling type_of_xmlNextElementSibling := by
  start_function "xmlNextElementSibling" ([[d m] o]) => arg_node
  prepare_parameters (d m o)
  -- the node a non-NULL handle refers to, named before the blocks are split so that their invariants can mention it
  obtain ⟨n, after, hn⟩ : ∃ (n : Node) (after : List Node),
      ∀ a, o = some a → m.Has o → Occurs n after m.children ∧ n.addr = a := by
    cases o with
    | none => exact ⟨default, [], fun a h => nomatch h⟩
    | some a =>
      by_cases hh : m.Has (some a)
      · obtain ⟨n, after, h1, h2⟩ := has_occurs hh
        exact ⟨n, after, fun b hb _ => by cases hb; exact ⟨h1, h2⟩⟩
      · exact ⟨default, [], fun _ _ h => absurd h hh⟩
  split_blocks ((
    -- where the nine `switch` cases meet, before `node = node->next`: the parent node is borrowed
    <[ "#17" := iprop(
      arg_node ◁ₗ (o @@ (optionalO (fun a => a @@ (&shr (xmlNodeTok (d)))) (null))) ∗
      d ◁ₗ docStructTy d (headAddr m.children) ∗
      n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) ∗
      (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) -∗ forestOwn d m.children) ∗
      ⌜Occurs n after m.children⌝ ∗ ⌜o = some n.addr⌝ ∗ ⌜Doc.hasElementSiblings n.kind = true⌝
    )]>
    -- the loop head
    <[ "#3" := iprop(
      ∃ suf : List Node,
      d ◁ₗ docStructTy d (headAddr m.children) ∗
      forestOwn d m.children ∗
      arg_node ◁ₗ ((headAddr suf) @@ (optionalO (fun a => a @@ (&shr (xmlNodeTok (d)))) (null))) ∗
      ⌜∀ n rest, suf = n :: rest → Occurs n rest m.children⌝ ∗
      ⌜m.nextElementSibling o = Node.firstElement suf⌝
    )]> ∅) : gmap label (IProp GF)) (([] : List Prop))
  · repeat liRStep
    case h.none => repeat liRStep
    li_unfold_lets_in_context
    obtain ⟨hocc, rfl⟩ := hn _ rfl ‹m.Has (some _)›
    irename : forestOwn d m.children => Hf
    ihave ⟨Hn, Hclose⟩ := forest_acc d hocc $$ Hf
    iterate 10 (all_goals (repeat liRStep))
    -- what is left is the `default` case: give the node back and return NULL
    li_unfold_lets_in_context
    irename : (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after)) => Hn
    ihave Hf := Hclose $$ Hn
    repeat liRStep
  · -- the nine cases, joined: read `node->next`, give the node back, enter the loop on the later siblings
    repeat liRStep
    li_unfold_lets_in_context
    irename : (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after)) => Hn
    irename : (iprop(n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) -∗ forestOwn d m.children) : IProp GF) => Hclose
    ihave Hf := Hclose $$ Hn
    have hocc := ‹Occurs n after m.children›
    have hch : ∀ (x : Node) (r : List Node), after = x :: r → Occurs x r m.children :=
      fun x r h => occurs_next (h ▸ hocc)
    have hfc := nextElementSibling_of_occurs hocc
    simp only [‹Doc.hasElementSiblings n.kind = true›, ite_true, Doc.nextElementSibling] at hfc
    liInst (fun x => x.1ₗ = after)
    repeat liRStep
  · repeat liRStep
    case a => repeat liRStep
    li_unfold_lets_in_context
    obtain ⟨rest, hsuf⟩ := cons_of_head? ‹suf.head? = some _›
    subst hsuf
    have hocc := ‹∀ (n : Node) (r : List Node), x'_1 :: rest = n :: r → Occurs n r m.children› x'_1 rest rfl
    irename : forestOwn d m.children => Hf
    ihave ⟨Hn, Hclose⟩ := forest_acc d hocc $$ Hf
    repeat liRStep
    case h2 =>
      -- not an element: move to the next sibling, give the node back, re-establish the invariant
      repeat liRStep
      li_unfold_lets_in_context
      irename : (x'_1.addr ◁ₗ nodeTy d x'_1.kind (childField x'_1) (headAddr rest)) => Hn
      ihave Hf := Hclose $$ Hn
      have hk : x'_1.kind ≠ NodeKind.element := fun h => ‹¬kindCode x'_1.kind = 1› (kindCode_eq_one.mpr h)
      have hocc' : ∀ (n : Node) (r : List Node), rest = n :: r → Occurs n r m.children :=
        fun n r h => occurs_next (h ▸ hocc)
      have hfe : m.nextElementSibling o = Node.firstElement rest := by
        rw [‹m.nextElementSibling o = _›, firstElement_cons_other hk]
      liInst (fun x => x.1ₗ = rest)
      repeat liRStep
    -- an element: give the node back and return it
    li_unfold_lets_in_context
    irename : (x'_1.addr ◁ₗ nodeTy d x'_1.kind (childField x'_1) (headAddr rest)) => Hn
    ihave Hf := Hclose $$ Hn
    have hk : x'_1.kind = NodeKind.element := kindCode_eq_one.mp ‹kindCode x'_1.kind = 1›
    have hres : m.nextElementSibling o = some x'_1.addr := by
      rw [‹m.nextElementSibling o = _›, firstElement_cons_element hk]
    repeat liRStep
  Unshelve
  liAllGoals unshelve_sidecond
  liAllGoals (try (exact hasElementSiblings_of_code ‹kindCode n.kind = _› (by decide)))
  liAllGoals (try (exact ⟨_, rfl⟩))
  liAllGoals (try (apply headAddr_some; assumption))
  liAllGoals (try (apply firstElement_exit <;> assumption))
  liAllGoals (try (
    have h := nextElementSibling_of_occurs ‹Occurs n after m.children›
    have hk := hasElementSiblings_false ‹kindCode n.kind ≠ 1› ‹kindCode n.kind ≠ 3› ‹kindCode n.kind ≠ 4› ‹kindCode n.kind ≠ 5› ‹kindCode n.kind ≠ 7› ‹kindCode n.kind ≠ 8› ‹kindCode n.kind ≠ 14› ‹kindCode n.kind ≠ 19› ‹kindCode n.kind ≠ 20›
    simpa [Doc.nextElementSibling, hk] using h))

end proofs.tree.tree_accessors.accessor_proofs
