import RefinedC.Typing
import proofs.tree.tree_accessors.generated_code
import proofs.client.count_items.xml_contract
import proofs.client.count_items.xml_facts
/-! Document ownership defined over the real libxml2 structs, with the typing rules and lemmas the body proofs use.
Everything here is proved. -/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
namespace proofs.tree.tree_accessors.doc_repr
open proofs.tree.tree_accessors.generated_code proofs.client.count_items.xml_contract
open proofs.client.count_items.xml_facts

/-- The C value of `xmlElementType`. -/
def kindCode : NodeKind → Int
  | .element => 1 | .attribute => 2 | .text => 3 | .cdataSection => 4 | .entityRef => 5 | .entity => 6 | .pi => 7
  | .comment => 8 | .document => 9 | .documentType => 10 | .documentFrag => 11 | .notation => 12
  | .htmlDocument => 13 | .dtd => 14 | .elementDecl => 15 | .attributeDecl => 16 | .entityDecl => 17
  | .namespaceDecl => 18 | .xincludeStart => 19 | .xincludeEnd => 20

/-- The address a `children` or `next` field holds: the first node of the chain, or NULL. -/
def headAddr (ns : List Node) : Option loc := ns.head?.map (·.addr)

/-- What a node's `children` field holds: the first child, except in an entity reference, where it is the node's
`link` (the entity declaration, which the reference does not own). -/
def childFieldOf (k : NodeKind) (link : Option loc) (cs : List Node) : Option loc :=
  if k = .entityRef then link else headAddr cs

def childField (n : Node) : Option loc := childFieldOf n.kind n.link n.children

/-- For the kinds whose children `xmlFirstElementChild` follows, the field is the first child. -/
theorem childField_of_hasElementChildren {n : Node} (h : Doc.hasElementChildren n.kind = true) :
    childField n = headAddr n.children := by
  cases n with | mk a k nm lk cs =>
  cases k <;> simp_all [childField, childFieldOf, Doc.hasElementChildren, Node.kind, Node.children]

section repr
variable {GF : BundledGFunctors} [TypeG GF]

/-- The fields every libxml2 node struct begins with (`tree.h` calls them the common part): `xmlNode`, `xmlAttr`,
`xmlDtd`, `xmlElement`, `xmlAttribute`, `xmlEntity` and `xmlDoc` all start with these, at these offsets, and differ
after them. The structs do not have one size (`xmlElement` is shorter than `xmlNode`), so a node of unknown kind
cannot be owned as a whole `struct _xmlNode`. -/
def nodeHead : struct_layout := {
  sl_members := [
    (some "_private", void*), (some "type", it_layout u32), (none, Layout 4 0), (some "name", void*),
    (some "children", void*), (some "last", void*), (some "parent", void*), (some "next", void*),
    (some "prev", void*), (some "doc", void*)],
  sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
}

/-- The common part is what the translated structs begin with. -/
theorem nodeHead_prefix :
    struct__xmlNode.sl_members.take 10 = nodeHead.sl_members ∧
    struct__xmlAttr.sl_members.take 10 = nodeHead.sl_members ∧
    struct__xmlDtd.sl_members.take 10 = nodeHead.sl_members ∧
    struct__xmlElement.sl_members.take 10 = nodeHead.sl_members ∧
    struct__xmlAttribute.sl_members.take 10 = nodeHead.sl_members ∧
    struct__xmlEntity.sl_members.take 10 = nodeHead.sl_members ∧
    struct__xmlDoc.sl_members.take 10 = nodeHead.sl_members := by decide

/-- The common part of a node: `type`, `children` and `next` as the model says, the other common fields arbitrary.
The rest of the node, whatever its kind, is not part of this ownership. -/
@[reducible] def nodeTy (d : loc) (k : NodeKind) (child next : Option loc) : RefinedType GF :=
  struct nodeHead [
    uninit void*, (kindCode k) @@ int u32, uninit void*,
    child @@ optionalO (fun a => a @@ &shr (xmlNodeTok d)) null,
    uninit void*, uninit void*,
    next @@ optionalO (fun a => a @@ &shr (xmlNodeTok d)) null,
    uninit void*, uninit void*]

mutual
def nodeOwn (d : loc) : Node → Option loc → IProp GF
  | .mk a k _ lk cs, nx => iprop(a ◁ₗ nodeTy d k (childFieldOf k lk cs) nx ∗ forestOwn d cs)
def forestOwn (d : loc) : List Node → IProp GF
  | [] => iprop(True)
  | n :: ns => iprop(nodeOwn d n (headAddr ns) ∗ forestOwn d ns)
end
/-- The `xmlDoc` struct: its `children` as the model says, every other field arbitrary. -/
@[reducible] def docStructTy (d : loc) (child : Option loc) : RefinedType GF :=
  struct struct__xmlDoc [
    uninit void*, uninit (it_layout u32), uninit void*,
    child @@ optionalO (fun a => a @@ &shr (xmlNodeTok d)) null,
    uninit void*, uninit void*, uninit void*, uninit void*, uninit void*,
    uninit (it_layout i32), uninit (it_layout i32),
    uninit void*, uninit void*, uninit void*, uninit void*, uninit void*, uninit void*, uninit void*, uninit void*,
    uninit (it_layout i32), uninit void*, uninit void*, uninit (it_layout i32), uninit (it_layout i32)]

/-- Owning a whole document with tree `m`: the `xmlDoc` struct and every node struct. -/
def xmldocTy (m : Doc) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own β l := match β with
    | .Own => iprop(l ◁ₗ docStructTy l (headAddr m.children) ∗ forestOwn l m.children)
    | .Shr => iprop(loc_in_bounds l 0)
  ty_own_val _ := iprop(True)
  ty_share l _ _ := by
    iintro ⟨H, _⟩
    ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := struct struct__xmlDoc _) l $$ H
    imodintro
    iapply loc_in_bounds_shorten l _ 0 (Nat.zero_le _) $$ Hb
  ty_shr_pers _ := by show Persistent (loc_in_bounds _ 0); infer_instance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

/-- The contract's resources with document ownership DEFINED, over the real structs. Only the "library ready"
resource is still assumed (`XmlGlobals`). -/
instance xmlLibC [XmlGlobals GF] : XmlLib GF where
  doc := xmldocTy
  ready := XmlGlobals.ready
  doc_in_bounds m β l := by
    cases β with
    | Own =>
      change iprop(l ◁ₗ docStructTy l (headAddr m.children) ∗ forestOwn l m.children) ⊢ _
      iintro ⟨H, _⟩
      ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := struct struct__xmlDoc _) l $$ H
      iapply loc_in_bounds_shorten l _ 0 (Nat.zero_le _) $$ Hb
    | Shr => exact .rfl

variable [XmlGlobals GF]

/-- Opening the document: the struct and the nodes become separate hypotheses. -/
theorem simpl_hyp_xmldoc (m : Doc) (l : loc) (M : LiModal GF) (T : IProp GF) :
    iprop(l ◁ₗ docStructTy l (headAddr m.children) -∗ forestOwn l m.children -∗ M.li_modal T) ⊢
      simplify_hyp ((m @@ xmldoc).ty_own .Own l) M T := by
  unfold simplify_hyp
  change _ ⊢ iprop(iprop(l ◁ₗ docStructTy l (headAddr m.children) ∗ forestOwn l m.children) -∗ _)
  iintro HT ⟨H1, H2⟩
  iapply HT $$ H1 H2
@[reducible] def simpl_hyp_xmldoc_inst := [instance simpl_hyp_xmldoc with 0]
attribute [instance 1001 - 0, li_instance] simpl_hyp_xmldoc_inst

/-- Closing the document: the converse of `simpl_hyp_xmldoc`. -/
theorem simpl_goal_xmldoc (m : Doc) (l : loc) (M : LiModal GF) (T : IProp GF) :
    iprop(l ◁ₗ docStructTy l (headAddr m.children) ∗ forestOwn l m.children ∗ T) ⊢
      simplify_goal M ((m @@ xmldoc).ty_own .Own l) T := by
  unfold simplify_goal
  change _ ⊢ M.li_modal iprop(iprop(l ◁ₗ docStructTy l (headAddr m.children) ∗ forestOwn l m.children) ∗ _)
  iintro ⟨H1, H2, HT⟩
  iapply M.li_modal_intro
  iframe H1 H2 HT
@[reducible] def simpl_goal_xmldoc_inst := [instance simpl_goal_xmldoc with 0]
attribute [instance 1001 - 0, li_instance] simpl_goal_xmldoc_inst

omit [XmlGlobals GF] in
/-- A place typed by a node handle is accessed through whatever ownership the context holds for that address. The
handle itself keeps its type. -/
theorem type_place_xmlNodeTok (K : List (place_ectx_item GF)) (a d : loc) (β1 : OwnState)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    find_in_context (FindLoc a) (fun (β2,ty2) =>
      typed_place K a β2 ty2 (fun l3 β3 ty3 typ R =>
        T l3 β3 ty3 (fun _ => xmlNodeTok d) (fun ty' => iprop((typ ty').ty_own β2 a ∗ R ty')))) ⊢
    typed_place K a β1 (xmlNodeTok d) T := by
  iintro H
  unfold typed_place
  iintro %Φ Hl HΦ
  isimp only [find_in_context, FindLoc] at H
  icases H with ⟨%bt, Hl2, HP⟩
  rcases bt with ⟨β2, ty2⟩
  isimp only [typed_place] at HP
  iapply HP $$ Hl2 [HΦ Hl]
  iintro %l3 %β3 %ty3 %typ %R Hl3 Hc HT
  iapply HΦ $$ Hl3 [Hc Hl] HT
  iintro %ty' Hl'
  imod Hc $$ Hl' with ⟨H1, H2⟩
  imodintro
  iframe H1 H2 Hl
@[reducible] def type_place_xmlNodeTok_inst := [instance type_place_xmlNodeTok]
attribute [instance 1001 - 0, li_instance] type_place_xmlNodeTok_inst

omit [XmlGlobals GF] in
/-- Reading a common field through an `xmlNode *` is reading that field of the common part: member access depends only
on the field's offset, and the two layouts give the common fields the same offsets. This is how the real code reads
`type`, `children` and `next` of a node whose kind it does not know. -/
theorem typed_place_head_eq (K : List (place_ectx_item GF)) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (f : var_name) (hoff : offset_of struct__xmlNode.sl_members f = offset_of nodeHead.sl_members f)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place (.GetMemberPCtx nodeHead f :: K) l β ty T ⊢
      typed_place (.GetMemberPCtx struct__xmlNode f :: K) l β ty T := by
  unfold typed_place
  simp only [place_to_wp, List.foldr_cons, place_item_to_wp, GetMember, hoff]
  exact .rfl

omit [XmlGlobals GF] in
theorem type_place_head_type (K : List (place_ectx_item GF)) (l : loc) (β : OwnState) (tys : List (RefinedType GF))
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place (.GetMemberPCtx nodeHead "type" :: K) l β (struct nodeHead tys) T ⊢
      typed_place (.GetMemberPCtx struct__xmlNode "type" :: K) l β (struct nodeHead tys) T :=
  typed_place_head_eq K l β _ "type" (by decide) T
@[reducible] def type_place_head_type_inst := [instance type_place_head_type]
attribute [instance 1001 - 0, li_instance] type_place_head_type_inst

omit [XmlGlobals GF] in
theorem type_place_head_children (K : List (place_ectx_item GF)) (l : loc) (β : OwnState)
    (tys : List (RefinedType GF))
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place (.GetMemberPCtx nodeHead "children" :: K) l β (struct nodeHead tys) T ⊢
      typed_place (.GetMemberPCtx struct__xmlNode "children" :: K) l β (struct nodeHead tys) T :=
  typed_place_head_eq K l β _ "children" (by decide) T
@[reducible] def type_place_head_children_inst := [instance type_place_head_children]
attribute [instance 1001 - 0, li_instance] type_place_head_children_inst

omit [XmlGlobals GF] in
theorem type_place_head_next (K : List (place_ectx_item GF)) (l : loc) (β : OwnState) (tys : List (RefinedType GF))
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place (.GetMemberPCtx nodeHead "next" :: K) l β (struct nodeHead tys) T ⊢
      typed_place (.GetMemberPCtx struct__xmlNode "next" :: K) l β (struct nodeHead tys) T :=
  typed_place_head_eq K l β _ "next" (by decide) T
@[reducible] def type_place_head_next_inst := [instance type_place_head_next]
attribute [instance 1001 - 0, li_instance] type_place_head_next_inst

omit [XmlGlobals GF] in
/-- Borrowing a node that occurs in a forest, and the way to give it back. -/
theorem forest_acc (d : loc) {n : Node} {after F : List Node} (h : Occurs n after F) :
    forestOwn (GF := GF) d F ⊢
      n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) ∗
      (n.addr ◁ₗ nodeTy d n.kind (childField n) (headAddr after) -∗ forestOwn d F) := by
  induction h with
  | here =>
    cases n with | mk a k nm lk cs =>
    simp only [forestOwn, nodeOwn, childField, Node.addr, Node.kind, Node.link, Node.children]
    iintro ⟨⟨H, Hc⟩, Hr⟩
    iframe H
    iintro H; iframe H Hc Hr
  | later n' ns _ ih =>
    simp only [forestOwn]
    iintro ⟨Hn, Hr⟩
    ihave ⟨H, Hclose⟩ := ih $$ Hr
    iframe H
    iintro H; iframe Hn; iapply Hclose $$ H
  | inside n' ns _ ih =>
    cases n' with | mk a k nm lk cs =>
    simp only [forestOwn, nodeOwn, Node.children] at ih ⊢
    iintro ⟨⟨Hs, Hc⟩, Hr⟩
    ihave ⟨H, Hclose⟩ := ih $$ Hc
    iframe H
    iintro H; iframe Hs Hr; iapply Hclose $$ H
end repr

theorem kindCode_eq_one {k : NodeKind} : kindCode k = 1 ↔ k = .element := by
  cases k <;> simp [kindCode]

theorem headAddr_some {ns : List Node} {n : Node} (h : ns.head? = some n) : ∃ a, headAddr ns = some a :=
  ⟨n.addr, by simp [headAddr, h]⟩

/-- At the end of the top-level chain with no element found, the document has no root element. -/
theorem root_exit {m : Doc} {suf : List Node}
    (h1 : m.children.find? (fun x => decide (x.kind = NodeKind.element)) =
      suf.find? (fun x => decide (x.kind = NodeKind.element)))
    (h2 : suf.head? = none) : headAddr suf = m.rootElement := by
  have hs : suf = [] := List.head?_eq_none_iff.mp h2
  subst hs
  simp [headAddr, Doc.rootElement, Node.firstElement, h1]

mutual
theorem mem_addrs_occurs (a : loc) : ∀ n : Node, a ∈ n.addrs →
    n.addr = a ∨ ∃ y after, Occurs y after n.children ∧ y.addr = a
  | .mk b k nm lk cs, h => by
    simp only [Node.addrs, List.mem_cons] at h
    rcases h with h | h
    · exact .inl h.symm
    · exact .inr (mem_addrsOfList_occurs a cs h)
theorem mem_addrsOfList_occurs (a : loc) : ∀ ns : List Node, a ∈ Node.addrsOfList ns →
    ∃ y after, Occurs y after ns ∧ y.addr = a
  | [], h => by simp [Node.addrsOfList] at h
  | n :: rest, h => by
    simp only [Node.addrsOfList, List.mem_append] at h
    rcases h with h | h
    · rcases mem_addrs_occurs a n h with h | ⟨y, after, ho, ha⟩
      · exact ⟨n, rest, .here, h⟩
      · exact ⟨y, after, .inside n rest ho, ha⟩
    · obtain ⟨y, after, ho, ha⟩ := mem_addrsOfList_occurs a rest h
      exact ⟨y, after, .later n rest ho, ha⟩
end

/-- A non-NULL handle that the document has is a node occurring in it. -/
theorem has_occurs {m : Doc} {a : loc} (h : m.Has (some a)) :
    ∃ n after, Occurs n after m.children ∧ n.addr = a :=
  mem_addrsOfList_occurs a m.children (h a rfl)

theorem firstElementChild_of_occurs {m : Doc} {n : Node} {after : List Node} (h : Occurs n after m.children) :
    m.firstElementChild (some n.addr) =
      if Doc.hasElementChildren n.kind then Node.firstElement n.children else none := by
  simp [Doc.firstElementChild, find_of_occurs h m.nodup]

theorem nextElementSibling_of_occurs {m : Doc} {n : Node} {after : List Node} (h : Occurs n after m.children) :
    m.nextElementSibling (some n.addr) =
      if Doc.hasElementSiblings n.kind then Node.firstElement after else none := by
  simp [Doc.nextElementSibling, find_of_occurs h m.nodup]

theorem firstElement_cons_element {x : Node} {rest : List Node} (h : x.kind = .element) :
    Node.firstElement (x :: rest) = some x.addr := by simp [Node.firstElement, h]

theorem firstElement_cons_other {x : Node} {rest : List Node} (h : x.kind ≠ .element) :
    Node.firstElement (x :: rest) = Node.firstElement rest := by simp [Node.firstElement, h]

theorem cons_of_head? {suf : List Node} {x : Node} (h : suf.head? = some x) : ∃ rest, suf = x :: rest := by
  cases suf with
  | nil => simp at h
  | cons n rest => simp at h; exact ⟨rest, by rw [h]⟩

/-- At the end of a sibling chain with no element found, there is none. -/
theorem firstElement_exit {r : Option loc} {suf : List Node} (h1 : r = Node.firstElement suf)
    (h2 : suf.head? = none) : r = none := by
  have hs : suf = [] := List.head?_eq_none_iff.mp h2
  subst hs; simpa [Node.firstElement] using h1

/-- The first node of a forest occurs in it. -/
theorem occurs_head {n : Node} {rest F : List Node} (h : F = n :: rest) : Occurs n rest F := h ▸ .here

/-- `xmlFirstElementChild`'s `switch`: the five case labels are exactly the kinds whose children are followed. -/
theorem hasElementChildren_of_code {k : NodeKind} {c : Int} (h : kindCode k = c)
    (hc : c = 1 ∨ c = 9 ∨ c = 11 ∨ c = 13 ∨ c = 17) : Doc.hasElementChildren k = true := by
  subst h; cases k <;> simp [kindCode, Doc.hasElementChildren] at hc ⊢

theorem hasElementChildren_false {k : NodeKind} (h1 : kindCode k ≠ 1) (h2 : kindCode k ≠ 9)
    (h3 : kindCode k ≠ 11) (h4 : kindCode k ≠ 13) (h5 : kindCode k ≠ 17) : Doc.hasElementChildren k = false := by
  cases k <;> simp_all [kindCode, Doc.hasElementChildren]

/-- `xmlNextElementSibling`'s `switch`: the nine case labels are exactly the kinds whose `next` is followed. -/
theorem hasElementSiblings_of_code {k : NodeKind} {c : Int} (h : kindCode k = c)
    (hc : c = 1 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 7 ∨ c = 8 ∨ c = 14 ∨ c = 19 ∨ c = 20) :
    Doc.hasElementSiblings k = true := by
  subst h; cases k <;> simp [kindCode, Doc.hasElementSiblings] at hc ⊢

theorem hasElementSiblings_false {k : NodeKind} (h1 : kindCode k ≠ 1) (h2 : kindCode k ≠ 3) (h3 : kindCode k ≠ 4)
    (h4 : kindCode k ≠ 5) (h5 : kindCode k ≠ 7) (h6 : kindCode k ≠ 8) (h7 : kindCode k ≠ 14)
    (h8 : kindCode k ≠ 19) (h9 : kindCode k ≠ 20) : Doc.hasElementSiblings k = false := by
  cases k <;> simp_all [kindCode, Doc.hasElementSiblings]

/-- The sibling after an occurring node occurs. -/
theorem occurs_next {n n' : Node} {rest F : List Node} (h : Occurs n (n' :: rest) F) : Occurs n' rest F := by
  induction h with
  | here => exact .later _ _ .here
  | later x ns _ ih => exact .later x ns ih
  | inside x ns _ ih => exact .inside x ns ih

end proofs.tree.tree_accessors.doc_repr
