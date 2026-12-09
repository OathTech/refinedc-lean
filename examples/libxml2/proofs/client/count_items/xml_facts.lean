import proofs.client.count_items.xml_contract
/-!
Facts about the document model of `xml_contract.lean`, proved from its definitions. Nothing here is assumed: these are
the consequences of the model that a client proof uses.
-/
open RefinedC.Caesium
namespace proofs.client.count_items.xml_facts
open proofs.client.count_items.xml_contract
open proofs.client.count_items.xml_contract.Node
open proofs.client.count_items.xml_contract.Doc

/-- `Occurs x after F`: the node `x` is somewhere in the forest `F`, and `after` are the siblings that follow it. -/
inductive Occurs (x : Node) (after : List Node) : List Node → Prop
  | here : Occurs x after (x :: after)
  | later (n : Node) (ns : List Node) : Occurs x after ns → Occurs x after (n :: ns)
  | inside (n : Node) (ns : List Node) : Occurs x after n.children → Occurs x after (n :: ns)

theorem addrs_eq (n : Node) : n.addrs = n.addr :: addrsOfList n.children := by
  cases n; rfl

theorem find_eq (a : loc) (n : Node) : find a n = findInList a n.children := by
  cases n; rfl

theorem elementCount_eq (n : Node) :
    n.elementCount = (if n.kind = .element then 1 else 0) + elementCountOfList n.children := by
  cases n; rfl

theorem Occurs.mem {x : Node} {after F : List Node} (h : Occurs x after F) : x.addr ∈ addrsOfList F := by
  induction h with
  | here => simp [addrsOfList, addrs_eq]
  | later n ns _ ih => simp [addrsOfList, ih]
  | inside n ns _ ih => simp [addrsOfList, addrs_eq, ih]

mutual
theorem find_none (a : loc) : ∀ n : Node, a ∉ n.addrs → find a n = none
  | Node.mk b k nm lk cs, h => by
    have h' : a ∉ addrsOfList cs := fun hm => h (by simp [addrs, hm])
    simpa [find] using findInList_none a cs h'
theorem findInList_none (a : loc) : ∀ ns : List Node, a ∉ addrsOfList ns → findInList a ns = none
  | [], _ => rfl
  | n :: ns, h => by
    have h1 : a ∉ n.addrs := fun hm => h (by simp [addrsOfList, hm])
    have h2 : a ∉ addrsOfList ns := fun hm => h (by simp [addrsOfList, hm])
    have hne : n.addr ≠ a := fun he => h1 (by rw [addrs_eq]; simp [he])
    simp [findInList, hne, find_none a n h1, findInList_none a ns h2]
end

/-- With distinct addresses, looking up the address of a node that occurs finds that node and its later siblings. -/
theorem find_of_occurs {x : Node} {after F : List Node} (h : Occurs x after F) :
    (addrsOfList F).Nodup → findInList x.addr F = some (x, after) := by
  induction h with
  | here => intro _; simp [findInList]
  | later n ns hocc ih =>
    intro hnd
    simp only [addrsOfList, List.nodup_append] at hnd
    obtain ⟨_, hns, hdisj⟩ := hnd
    have hx : x.addr ∈ addrsOfList ns := hocc.mem
    have h1 : x.addr ∉ n.addrs := fun hm => hdisj _ hm _ hx rfl
    have hne : n.addr ≠ x.addr := fun he => h1 (by rw [addrs_eq]; simp [he])
    simp [findInList, hne, find_none _ n h1, ih hns]
  | inside n ns hocc ih =>
    intro hnd
    simp only [addrsOfList, List.nodup_append] at hnd
    obtain ⟨hn, _, _⟩ := hnd
    rw [addrs_eq, List.nodup_cons] at hn
    have hx : x.addr ∈ addrsOfList n.children := hocc.mem
    have hne : n.addr ≠ x.addr := fun he => hn.1 (he ▸ hx)
    simp [findInList, hne, find_eq, ih hn.2]

mutual
theorem find_sound (a : loc) : ∀ (n : Node) (y : Node) (after : List Node),
    find a n = some (y, after) → Occurs y after n.children ∧ y.addr = a
  | Node.mk b k nm lk cs, y, after, h => by
    simpa [Node.children] using findInList_sound a cs y after (by simpa [find] using h)
theorem findInList_sound (a : loc) : ∀ (ns : List Node) (y : Node) (after : List Node),
    findInList a ns = some (y, after) → Occurs y after ns ∧ y.addr = a
  | [], _, _, h => by simp [findInList] at h
  | n :: ns, y, after, h => by
    by_cases he : n.addr = a
    · simp [findInList, he] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.here, he⟩
    · simp only [findInList, he, ite_false] at h
      cases hf : find a n with
      | some r =>
        obtain ⟨y', after'⟩ := r
        simp [hf, Option.orElse] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.inside n ns (find_sound a n _ _ hf).1, (find_sound a n _ _ hf).2⟩
      | none =>
        simp [hf, Option.orElse] at h
        exact ⟨.later n ns (findInList_sound a ns y after h).1, (findInList_sound a ns y after h).2⟩
end

/-- A node occurring in the children of an occurring node occurs. -/
theorem Occurs.child {x y : Node} {after after' F : List Node} (h : Occurs x after F)
    (hy : Occurs y after' x.children) : Occurs y after' F := by
  induction h with
  | here => exact .inside _ _ hy
  | later n ns _ ih => exact .later n ns ih
  | inside n ns _ ih => exact .inside n ns ih

theorem Occurs.elementCount_le {x : Node} {after F : List Node} (h : Occurs x after F) :
    x.elementCount ≤ elementCountOfList F := by
  induction h with
  | here => simp [elementCountOfList]
  | later n ns _ ih => simp only [elementCountOfList]; omega
  | inside n ns _ ih => simp only [elementCountOfList]; rw [elementCount_eq n]; omega

theorem firstElement_eq (ns : List Node) : firstElement ns = (elements ns)[0]? := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases hk : n.kind = .element <;> simp_all [firstElement, elements, List.find?, List.filter]

/-- The `i`-th element of a sibling chain is a node of the chain, and the first element after it is the next one. -/
theorem elements_getElem? (ns : List Node) (i : Nat) (a : loc) (h : (elements ns)[i]? = some a) :
    ∃ y after, Occurs y after ns ∧ y.addr = a ∧ y.kind = .element ∧ firstElement after = (elements ns)[i + 1]? := by
  induction ns generalizing i with
  | nil => simp [elements] at h
  | cons n ns ih =>
    by_cases hk : n.kind = .element
    · have he : elements (n :: ns) = n.addr :: elements ns := by simp [elements, List.filter, hk]
      rw [he] at h ⊢
      cases i with
      | zero =>
        simp at h
        exact ⟨n, ns, .here, h, hk, by simp [firstElement_eq]⟩
      | succ j =>
        simp at h
        obtain ⟨y, after, ho, ha, hyk, hf⟩ := ih j h
        exact ⟨y, after, .later n ns ho, ha, hyk, by simpa using hf⟩
    · have he : elements (n :: ns) = elements ns := by simp [elements, List.filter, hk]
      rw [he] at h ⊢
      obtain ⟨y, after, ho, ha, hyk, hf⟩ := ih i h
      exact ⟨y, after, .later n ns ho, ha, hyk, hf⟩

theorem elements_length_le (ns : List Node) : (elements ns).length ≤ elementCountOfList ns := by
  induction ns with
  | nil => simp [elements, elementCountOfList]
  | cons n ns ih =>
    simp only [elementCountOfList]; rw [elementCount_eq n]
    by_cases hk : n.kind = .element <;> simp_all [elements, List.filter] <;> omega


theorem has_none (m : Doc) : m.Has none := by intro a h; cases h

theorem has_rootElement (m : Doc) : m.Has m.rootElement := by
  intro a h
  rw [rootElement, firstElement_eq] at h
  obtain ⟨y, after, ho, ha, _, _⟩ := elements_getElem? _ 0 a h
  exact ha ▸ ho.mem

theorem firstElementChild_eq (m : Doc) (o : Option loc) :
    m.firstElementChild o = (m.elementChildren o)[0]? := by
  cases o with
  | none => rfl
  | some a =>
    cases hf : findInList a m.children with
    | none => simp [firstElementChild, elementChildren, hf]
    | some r =>
      obtain ⟨n, aft⟩ := r
      by_cases hk : hasElementChildren n.kind = true <;>
        simp [firstElementChild, elementChildren, hf, hk, firstElement_eq]

/-- An element child enumerated from `o`: the node it is, where it sits, and what follows it. -/
theorem elementChildren_getElem? (m : Doc) (o : Option loc) (i : Nat) (a : loc)
    (h : (m.elementChildren o)[i]? = some a) :
    ∃ y after, Occurs y after m.children ∧ y.addr = a ∧ y.kind = .element ∧
      firstElement after = (m.elementChildren o)[i + 1]? := by
  cases o with
  | none => simp [elementChildren] at h
  | some p =>
    cases hf : findInList p m.children with
    | none => simp [elementChildren, hf] at h
    | some r =>
      obtain ⟨n, aft⟩ := r
      by_cases hk : hasElementChildren n.kind = true
      · simp only [elementChildren, hf, hk, ite_true] at h ⊢
        obtain ⟨y, after, ho, ha, hyk, hn⟩ := elements_getElem? _ i a h
        exact ⟨y, after, (findInList_sound p _ n aft hf).1.child ho, ha, hyk, hn⟩
      · simp [elementChildren, hf, hk] at h

theorem has_elementChildren (m : Doc) (o : Option loc) (i : Nat) : m.Has ((m.elementChildren o)[i]?) := by
  intro a h
  obtain ⟨y, after, ho, ha, _, _⟩ := elementChildren_getElem? m o i a h
  exact ha ▸ ho.mem

theorem nextElementSibling_elementChildren (m : Doc) (o : Option loc) (i : Nat) :
    m.nextElementSibling ((m.elementChildren o)[i]?) = (m.elementChildren o)[i + 1]? := by
  cases h : (m.elementChildren o)[i]? with
  | none =>
    have : (m.elementChildren o)[i + 1]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢; omega
    simp [nextElementSibling, this]
  | some a =>
    obtain ⟨y, after, ho, ha, hk, hn⟩ := elementChildren_getElem? m o i a h
    have hf := find_of_occurs ho m.nodup
    rw [ha] at hf
    simp [nextElementSibling, hf, hk, hasElementSiblings, hn]

theorem elementChildren_length_le (m : Doc) (o : Option loc) :
    (m.elementChildren o).length ≤ m.elementCount := by
  cases o with
  | none => simp [elementChildren]
  | some p =>
    cases hf : findInList p m.children with
    | none => simp [elementChildren, hf]
    | some r =>
      obtain ⟨n, aft⟩ := r
      by_cases hk : hasElementChildren n.kind = true
      · have h1 := elements_length_le n.children
        have h2 := (findInList_sound p _ n aft hf).1.elementCount_le
        rw [elementCount_eq n] at h2
        simp only [elementChildren, hf, hk, ite_true, Doc.elementCount]; omega
      · simp [elementChildren, hf, hk]

/-! ## The specified inputs -/

theorem RendersList.all_elements : ∀ {cs : List Shape} {bs : List Int}, RendersList cs bs →
    ∀ c ∈ cs, c.kind = .element
  | _, _, .nil => by simp
  | _, _, .cons t ts b bs' ht hts => by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · cases ht <;> rfl
    · exact RendersList.all_elements hts c hc

theorem Renders.children_elements {t : Shape} {bs : List Int} (h : Renders t bs) :
    t.kind = .element ∧ ∀ c ∈ t.children, c.kind = .element := by
  cases h with
  | empty n _ => exact ⟨rfl, by simp [Shape.children]⟩
  | nested n cs inner _ hcs => exact ⟨rfl, RendersList.all_elements hcs⟩

theorem Node.shapeOfList_length (ns : List Node) : (Node.shapeOfList ns).length = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.shapeOfList, ih]

theorem Node.shape_kind (n : Node) : n.shape.kind = n.kind := by cases n; rfl
theorem Node.shape_children (n : Node) : n.shape.children = Node.shapeOfList n.children := by cases n; rfl

theorem Node.elements_length_of_all (ns : List Node) (h : ∀ c ∈ Node.shapeOfList ns, c.kind = .element) :
    (Node.elements ns).length = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hk : n.kind = .element := by
      rw [← Node.shape_kind]; exact h _ (by simp [Node.shapeOfList])
    have := ih (fun c hc => h c (by simp [Node.shapeOfList, hc]))
    simp [Node.elements, List.filter, hk] at this ⊢
    exact this

/-- For a specified input, the children a client enumerates from the root element are exactly the children of the
element the input denotes. -/
theorem Doc.Denotes.count {m : Doc} {bytes : List Int} (h : m.Denotes bytes) (t : Shape) (ht : InSpec t bytes) :
    (m.elementChildren m.rootElement).length = t.children.length := by
  have hs := h t ht
  obtain ⟨hk, hc⟩ := Renders.children_elements ht.1
  match hm : m.children, hs with
  | [x], hs =>
    simp only [Node.shapeOfList, List.cons.injEq, and_true] at hs
    have hxk : x.kind = .element := by rw [← Node.shape_kind, hs]; exact hk
    have hroot : m.rootElement = some x.addr := by simp [Doc.rootElement, hm, Node.firstElement, hxk]
    have hall : ∀ c ∈ Node.shapeOfList x.children, c.kind = .element := by
      rw [← Node.shape_children, hs]; exact hc
    rw [hroot]
    simp only [Doc.elementChildren, hm, Node.findInList, ite_true, hxk, Doc.hasElementChildren]
    rw [Node.elements_length_of_all _ hall, ← Node.shapeOfList_length, ← Node.shape_children, hs]
  | [], hs => simp [Node.shapeOfList] at hs
  | _ :: _ :: _, hs => simp [Node.shapeOfList] at hs

/-- When the enumeration of the root's child elements has run out at index `i`, `i` is the number of children of the
element a specified input denotes. -/
theorem count_done {m : Doc} {bytes : List Int} {i : Nat} {t : Shape} (h : m.Denotes bytes)
    (hle : i ≤ (m.elementChildren m.rootElement).length) (hn : (m.elementChildren m.rootElement)[i]? = none)
    (ht : InSpec t bytes) : i = t.children.length := by
  rw [← Doc.Denotes.count h t ht]
  rw [List.getElem?_eq_none_iff] at hn
  omega

end proofs.client.count_items.xml_facts
