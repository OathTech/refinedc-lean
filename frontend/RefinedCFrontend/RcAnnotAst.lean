/-!
# RefinedCFrontend.RcAnnotAst — the annotation AST of `frontend/rc_annot.ml` (RefinedC 2e89846b), like for like
-/

namespace RefinedCFrontend.RcAnnot

/-- `'a quot_elt`. -/
inductive QuotElt (α : Type) where
  | plain (s : String)
  | anti (a : α)
  deriving Repr, BEq

abbrev Ident := String
abbrev Pattern := List Ident

mutual
/-- `coq_expr`. -/
inductive CoqExpr where
  | ident (x : String)
  | all (t : List (QuotElt TypeExpr))
/-- `constr`. -/
inductive Constr where
  | iris (t : List (QuotElt TypeExpr))
  | exist (x : String) (a : Option CoqExpr) (c : Constr)
  | own (x : String) (k : PtrKind) (ty : TypeExpr)
  | val (x : String) (ty : TypeExpr)
  | coq (e : CoqExpr)
  | glob (x : String) (ty : TypeExpr)
/-- `ptr_kind`. -/
inductive PtrKind where
  | own
  | shr
  | frac (e : CoqExpr)
/-- `type_expr`. -/
inductive TypeExpr where
  | refine (e : CoqExpr) (ty : TypeExpr)
  | dots
  | exists (p : Pattern) (a : Option CoqExpr) (ty : TypeExpr)
  | constr (ty : TypeExpr) (c : Constr)
  | params (id : Ident) (args : List TypeExprArg)
  | list (tys : List TypeExpr)
  | coq (e : CoqExpr)
/-- `type_expr_arg`. -/
inductive TypeExprArg where
  | expr (ty : TypeExpr)
  | lambda (p : Pattern) (a : Option CoqExpr) (tya : TypeExprArg)
end

/-- `coq_term` / `iris_term` = `type_expr quoted`. -/
abbrev CoqTerm := List (QuotElt TypeExpr)

/-- `annot_arg = int * int * coq_expr`. -/
abbrev AnnotArg := Nat × Nat × CoqExpr

/-- `tag_spec = string * (string * coq_expr) list`. -/
abbrev TagSpec := String × List (String × CoqExpr)

/-- `manual_proof = string * string * string` (load path, module, lemma). -/
abbrev ManualProof := String × String × String

/-- `typedef` (from `//@rc::typedef` comments). -/
structure Typedef where
  id : String
  refinements : List (Ident × CoqExpr)
  parameters : List (Ident × CoqExpr)
  body : TypeExpr
  immovable : Bool
  unfoldOrder : Nat

/-- `default_unfold_order`. -/
def defaultUnfoldOrder : Nat := 100

/-- `annot` (the parsed form of one `rc::` attribute). -/
inductive Annot where
  | context (l : List (Ident × CoqExpr))
  | instantiate (l : List (Ident × CoqExpr))
  | parameters (l : List (Ident × CoqExpr))
  | refinedBy (l : List (Ident × CoqExpr))
  | typedef (e : Ident × TypeExpr)
  | size (e : CoqExpr)
  | exist (l : List (Ident × CoqExpr))
  | lets (l : List (Ident × Option CoqExpr × CoqExpr))
  | constraint (l : List Constr)
  | immovable
  | taggedUnion (e : CoqExpr)
  | unionTag (t : TagSpec)
  | field (ty : TypeExpr)
  | global (ty : TypeExpr)
  | args (l : List TypeExpr)
  | requires (l : List Constr)
  | returns (ty : TypeExpr)
  | ensures (l : List Constr)
  | annot (s : String)
  | assert
  | invVars (l : List (Ident × TypeExpr))
  | annotArgs (l : List AnnotArg)
  | tactics (l : List String)
  | trustMe
  | skip
  | manual (m : ManualProof)
  | block
  | fullBlock
  | inlined
  | unfoldOrder (i : Nat)

/-- `proof_kind`. -/
inductive ProofKind where
  | normal
  | skipped
  | trusted
  | manual (m : ManualProof)
  | inlined

def ProofKind.isNormal : ProofKind → Bool | .normal => true | _ => false
def ProofKind.isSkipped : ProofKind → Bool | .skipped => true | _ => false
def ProofKind.isInlined : ProofKind → Bool | .inlined => true | _ => false

/-- `function_annot`. -/
structure FunctionAnnot where
  parameters : List (Ident × CoqExpr)
  context : List (Ident × CoqExpr)
  instantiations : List (Ident × CoqExpr)
  args : List TypeExpr
  returns : TypeExpr
  exists_ : List (Ident × CoqExpr)
  requires : List Constr
  ensures : List Constr
  tactics : List String
  proofKind : ProofKind

/-- `member_annot`. -/
inductive MemberAnnot where
  | none
  | field (ty : TypeExpr)
  | utag (t : TagSpec)

/-- `basic_struct_annot`. -/
structure BasicStructAnnot where
  parameters : List (Ident × CoqExpr)
  refinedBy : List (Ident × CoqExpr)
  exists_ : List (Ident × CoqExpr)
  lets : List (Ident × Option CoqExpr × CoqExpr)
  constrs : List Constr
  size : Option CoqExpr
  typedef : Option (Ident × TypeExpr)
  immovable : Bool
  unfoldOrder : Nat

/-- `default_basic_struct_annot` — and the test `annot = default_basic_struct_annot` (every field at its default). -/
def BasicStructAnnot.isDefault (a : BasicStructAnnot) : Bool :=
  a.parameters.isEmpty && a.refinedBy.isEmpty && a.exists_.isEmpty && a.lets.isEmpty && a.constrs.isEmpty &&
  a.size.isNone && a.typedef.isNone && !a.immovable && a.unfoldOrder == defaultUnfoldOrder

/-- `basic_struct_annot_defines_type`. -/
def BasicStructAnnot.definesType (a : BasicStructAnnot) : Bool :=
  !a.refinedBy.isEmpty || a.typedef.isSome

/-- These annotations define a body only inside an enclosing field's `...`. -/
def BasicStructAnnot.isInlineOnly (a : BasicStructAnnot) : Bool :=
  !a.isDefault && !a.definesType

/-- `struct_annot`. -/
inductive StructAnnot where
  | union
  | basic (a : BasicStructAnnot)
  | taggedU (e : CoqExpr)

/-- `state_descr`. -/
structure StateDescr where
  exists_ : List (Ident × CoqExpr)
  constrs : List Constr
  invVars : List (Ident × TypeExpr)

/-- `raw_expr_annot`. -/
inductive RawExprAnnot where
  | annot (s : String)
  | assert (sd : StateDescr)

/-- `global_annot`. -/
structure GlobalAnnot where
  parameters : List (Ident × CoqExpr)
  type : TypeExpr

end RefinedCFrontend.RcAnnot
