import RefinedC.Typing
/-!
The Lean side of the assumed libxml2 client contract (`libxml2_contract.h`), for libxml2 v2.15.4 (`96498992`).

Review status: the shape was agreed with the owner on 2026-11-24; the text has not had a line-by-line owner review.
Which library bodies are proved against it is in the README.

Three things are here:

* the document model (`NodeKind`, `Node`, `Doc`) and the pure functions the accessor contracts are stated with;
* `InSpec`, the specified inputs: a deliberately tiny language of nested tags, with the tree each such input denotes.
  The contract says what the parser returns only for these inputs. For every other input, well-formed XML or not, it
  promises safety and nothing about the result. No definition of "valid XML" is used anywhere;
* `XmlLib`, the class of everything assumed about the library's resources: the ownership of a live document and the
  "library ready" resource. A theorem about a client is stated for every instance of it. Proving library bodies means
  constructing its fields over the real structs and globals.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
namespace proofs.client.count_items.xml_contract

/-! ## Model -/

/-- `xmlElementType` (`include/libxml/tree.h`), all twenty values, in the header's order (C values 1 to 20). -/
inductive NodeKind where
  | element | attribute | text | cdataSection | entityRef | entity | pi | comment | document | documentType
  | documentFrag | notation | htmlDocument | dtd | elementDecl | attributeDecl | entityDecl | namespaceDecl
  | xincludeStart | xincludeEnd
  deriving DecidableEq, Repr, Inhabited

/-- A node without its address: its `type` field, the bytes of the string its `name` field points to, and its
children. This is what an input denotes; two parses of one input differ only in addresses. -/
inductive Shape where
  | mk (kind : NodeKind) (name : List Int) (children : List Shape)
  deriving Inhabited

namespace Shape
def kind : Shape → NodeKind | mk k _ _ => k
def name : Shape → List Int | mk _ n _ => n
def children : Shape → List Shape | mk _ _ cs => cs

mutual
/-- The nesting depth of a shape: 1 for a node without children. -/
def depth : Shape → Nat
  | mk _ _ cs => 1 + depthOfList cs
def depthOfList : List Shape → Nat
  | [] => 0
  | s :: ss => max (depth s) (depthOfList ss)
end
end Shape

/-- A node: the address of its struct, its `type` field, its name, and the nodes reached from its `children` field
along `next`.

`name` is not yet tied to memory by any definition of document ownership: no function proved so far reads a name,
and the ownership in `doc_repr.lean` of the library side leaves the `name` field arbitrary. It is in the model because the specified
inputs denote named elements.

Every kind of node is a `Node`, not only elements: comments, processing instructions, CDATA sections, whitespace text,
entity references and the DTD node all appear in sibling chains.

`link` is only for an `entityRef` node: it is what that node's `children` field holds. In libxml2 that is the address
of the entity declaration (`xmlNewReference`, `tree.c`), a node the DTD owns, so it is recorded as an address and the
node's `children` here are the empty list. For every other kind `link` means nothing.

Attributes, namespaces and content are not modelled yet. -/
inductive Node where
  | mk (addr : loc) (kind : NodeKind) (name : List Int) (link : Option loc) (children : List Node)
  deriving Inhabited

namespace Node
def addr : Node → loc | mk a _ _ _ _ => a
def kind : Node → NodeKind | mk _ k _ _ _ => k
def name : Node → List Int | mk _ _ n _ _ => n
def link : Node → Option loc | mk _ _ _ l _ => l
def children : Node → List Node | mk _ _ _ _ cs => cs

mutual
/-- The addresses of a node and all its descendants. -/
def addrs : Node → List loc
  | mk a _ _ _ cs => a :: addrsOfList cs
/-- The addresses of all nodes of a forest. -/
def addrsOfList : List Node → List loc
  | [] => []
  | n :: ns => addrs n ++ addrsOfList ns
end

mutual
/-- The number of `element` nodes among a node and its descendants. -/
def elementCount : Node → Nat
  | mk _ k _ _ cs => (if k = .element then 1 else 0) + elementCountOfList cs
def elementCountOfList : List Node → Nat
  | [] => 0
  | n :: ns => elementCount n + elementCountOfList ns
end

mutual
/-- The node at address `a` in a forest, with the siblings that follow it (its `next` chain). -/
def find (a : loc) : Node → Option (Node × List Node)
  | mk _ _ _ _ cs => findInList a cs
def findInList (a : loc) : List Node → Option (Node × List Node)
  | [] => none
  | n :: ns => if n.addr = a then some (n, ns) else (find a n).orElse fun _ => findInList a ns
end

mutual
/-- A node with the addresses forgotten. -/
def shape : Node → Shape
  | mk _ k n _ cs => .mk k n (shapeOfList cs)
def shapeOfList : List Node → List Shape
  | [] => []
  | n :: ns => shape n :: shapeOfList ns
end

/-- The address of the first `element` node of a sibling chain. -/
def firstElement (ns : List Node) : Option loc := (ns.find? (·.kind = .element)).map (·.addr)

/-- The addresses of the `element` nodes of a sibling chain, in order. -/
def elements (ns : List Node) : List loc := (ns.filter (·.kind = .element)).map (·.addr)
end Node

/-- A document: the nodes reached from the `children` field of the `xmlDoc` along `next`. No two nodes share an
address. -/
structure Doc where
  children : List Node
  nodup : (Node.addrsOfList children).Nodup

instance : Inhabited Doc := ⟨⟨[], List.nodup_nil⟩⟩

namespace Doc
/-- The node handle `o` is NULL or the address of a node of `m`. -/
def Has (m : Doc) (o : Option loc) : Prop := ∀ a, o = some a → a ∈ Node.addrsOfList m.children

/-- The number of `element` nodes in the document. -/
def elementCount (m : Doc) : Nat := Node.elementCountOfList m.children

/-- `xmlDocGetRootElement` (`tree.c:4674`): the first `element` among the document's children. -/
def rootElement (m : Doc) : Option loc := Node.firstElement m.children

/-- The kinds whose `children` field `xmlFirstElementChild` (`tree.c:3196`) follows; its `switch`. -/
def hasElementChildren : NodeKind → Bool
  | .element | .document | .documentFrag | .htmlDocument | .entityDecl => true
  | _ => false

/-- The kinds whose `next` field `xmlNextElementSibling` (`tree.c:3296`) follows; its `switch`. -/
def hasElementSiblings : NodeKind → Bool
  | .element | .text | .cdataSection | .entityRef | .pi | .comment | .dtd | .xincludeStart | .xincludeEnd => true
  | _ => false

/-- The child elements a caller can enumerate from the handle `o` with `xmlFirstElementChild` and then
`xmlNextElementSibling`. Empty for NULL and for a node kind outside `hasElementChildren`. -/
def elementChildren (m : Doc) : Option loc → List loc
  | none => []
  | some a =>
    match Node.findInList a m.children with
    | some (n, _) => if hasElementChildren n.kind then Node.elements n.children else []
    | none => []

/-- `xmlFirstElementChild`: NULL for NULL; otherwise by the node's kind. -/
def firstElementChild (m : Doc) : Option loc → Option loc
  | none => none
  | some a =>
    match Node.findInList a m.children with
    | some (n, _) => if hasElementChildren n.kind then Node.firstElement n.children else none
    | none => none

/-- `xmlNextElementSibling`: NULL for NULL; otherwise by the node's kind. -/
def nextElementSibling (m : Doc) : Option loc → Option loc
  | none => none
  | some a =>
    match Node.findInList a m.children with
    | some (n, after) => if hasElementSiblings n.kind then Node.firstElement after else none
    | none => none
end Doc

/-- The parser options the contract is stated for: `XML_PARSE_NOERROR | XML_PARSE_NOWARNING` (`1<<5 | 1<<6`,
`include/libxml/parser.h`). With them nothing is reported through the replaceable error handlers. -/
def parseOptions : Int := 96

/-! ## The specified inputs

The whole specification of parsing. An input is in the specification when it is exactly the text of one element built
from the two forms below, with nothing before, between or after the tags: no XML declaration, whitespace, text,
attributes, comments, namespaces or entities. Such an input denotes one tree of `element` nodes. -/

/-- A tag name of the specified inputs: an ASCII letter followed by ASCII letters and digits. -/
def NameStart (c : Int) : Prop := (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122)
def NameChar (c : Int) : Prop := NameStart c ∨ (48 ≤ c ∧ c ≤ 57)
def TagName : List Int → Prop
  | [] => False
  | c :: cs => NameStart c ∧ ∀ x ∈ cs, NameChar x

mutual
/-- `Renders t bytes`: `bytes` is the text of the element tree `t`. `<`, `/` and `>` are 60, 47 and 62. -/
inductive Renders : Shape → List Int → Prop
  /-- `<name/>` -/
  | empty (n : List Int) : TagName n → Renders (.mk .element n []) ([60] ++ n ++ [47, 62])
  /-- `<name>` children `</name>` -/
  | nested (n : List Int) (cs : List Shape) (inner : List Int) : TagName n → RendersList cs inner →
      Renders (.mk .element n cs) ([60] ++ n ++ [62] ++ inner ++ [60, 47] ++ n ++ [62])
/-- The texts of a sequence of elements, one after another. -/
inductive RendersList : List Shape → List Int → Prop
  | nil : RendersList [] []
  | cons (t : Shape) (ts : List Shape) (b bs : List Int) : Renders t b → RendersList ts bs →
      RendersList (t :: ts) (b ++ bs)
end

/-- The nesting the specification covers. libxml2 refuses documents nested deeper than 256
(`xmlParserMaxDepth`, `include/libxml/parserInternals.h`); the bound here is well inside that. -/
def maxSpecDepth : Nat := 100

/-- `InSpec t bytes`: the input `bytes` is in the specification and denotes the root element `t`. -/
def InSpec (t : Shape) (bytes : List Int) : Prop := Renders t bytes ∧ t.depth ≤ maxSpecDepth

/-- ASSUMED of `xmlReadMemory`: a document it returns for a specified input is the tree that input denotes, the root
element alone at the top level. It is stated for a returned document only: NULL is always possible (allocation
failure), also for a specified input. For an unspecified input this holds of every document. -/
def Doc.Denotes (m : Doc) (bytes : List Int) : Prop := ∀ t, InSpec t bytes → Node.shapeOfList m.children = [t]

/-! ## Assumed resources -/

section resources
variable {GF : BundledGFunctors} [TypeG GF]

/-- ASSUMED: the library's resources, opaque to clients.

* `doc m`, at the address of an `xmlDoc`: the ownership of a whole live document whose tree is `m`, every node
  included. `xmlFreeDoc` consumes it, which is what makes a node handle unusable afterwards.
* `ready`: libxml2's global state is in its default configuration (allocator function pointers, error handlers,
  initialisation). To be defined over the real globals when library bodies are proved.
* `doc_in_bounds`: a live document's address is a valid pointer, so that it can be compared with NULL. -/
class XmlLib (GF : BundledGFunctors) [TypeG GF] where
  doc : Doc → RefinedType GF
  ready : IProp GF
  doc_in_bounds (m : Doc) (β : OwnState) (l : loc) : (doc m).ty_own β l ⊢ loc_in_bounds l 0

/-- ASSUMED: the "library ready" resource on its own, for use where document ownership is defined and not assumed. -/
class XmlGlobals (GF : BundledGFunctors) [TypeG GF] where
  ready : IProp GF

variable [XmlLib GF]

/-- `m @ xmldoc`: the document resource, refined by its model. -/
def xmldoc : RType GF Doc := ⟨XmlLib.doc⟩

/-- `[xml_ready]`: the "library ready" resource. -/
def xml_ready : IProp GF := XmlLib.ready

@[li_instance] instance (priority := 1001 - 0) xmldoc_loc_in_bounds (m : Doc) (β : OwnState) :
    LocInBounds (m @@ xmldoc (GF := GF)) β 0 where
  loc_in_bounds_in_bounds l := XmlLib.doc_in_bounds m β l

omit [XmlLib GF] in
/-- A node handle of the document at `d`: a pointer that may be compared with NULL, and nothing more. It carries no
permission to read the node; every accessor also takes the document resource. The index `d` only names the document,
so that an accessor call finds which document resource to use. Which node of the model the handle is, is its
refinement in `optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>` together with `Doc.Has`. -/
def xmlNodeTok (_d : loc) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own _ l := loc_in_bounds l 0
  ty_own_val _ := iprop(True)
  ty_share _ _ _ := by iintro H; imodintro; iexact H
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

omit [XmlLib GF] in
@[li_instance] instance (priority := 1001 - 0) xmlNodeTok_loc_in_bounds (d : loc) (β : OwnState) :
    LocInBounds (xmlNodeTok (GF := GF) d) β 0 where
  loc_in_bounds_in_bounds l := by dsimp only [xmlNodeTok]; iintro H; iexact H
end resources

hint_opaque xmldoc : typeclass_instances
hint_opaque xmlNodeTok : typeclass_instances

end proofs.client.count_items.xml_contract
