import RefinedC.Typing.TypeClasses
import RefinedC.Iris.Typing
import RefinedC.Iris.ConditionalLifting

/-
FOLLOWED: RefinedC 2e89846b, theories/typing/programs.v:10–200, 341–345.
Logical judgment definitions with upstream's hint modes as output parameters
(`LearnAlignment + + + + -`, `SimpleSubsumePlace + + + ! -`, `SimpleSubsumeVal + + ! ! -`;
Lean has no `!` mode). The `iProp_to_Prop` wrapper classes wait on Lithium's definitions.v.
The unused annotation arguments are retained; statement blocks use the port map.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

class Learnable (P : IProp GF) where
  learnable_data : IProp GF
  learnable_learn : P ⊢ □ learnable_data

class LearnAlignment (β : OwnState) (ty : RefinedType GF) (n : outParam (Option Nat)) : Prop where
  learnalign_learn (l : loc) : ty.ty_own β l ⊢ ⌜match n with | some n => aligned_to l n | none => True⌝

class SimpleSubsumePlace (ty1 ty2 : RefinedType GF) (P : outParam (IProp GF)) : Prop where
  simple_subsume_place (l : loc) (β : OwnState) : P ⊢ ty1.ty_own β l -∗ ty2.ty_own β l

class SimpleSubsumeVal (ty1 ty2 : RefinedType GF) (P : outParam (IProp GF)) : Prop where
  simple_subsume_val (v : val) : P ⊢ ty1.ty_own_val v -∗ ty2.ty_own_val v

def copy_as (l : loc) (β : OwnState) (ty : RefinedType GF) (T : RefinedType GF → IProp GF) : IProp GF :=
  iprop(ty.ty_own β l -∗ ∃ ty', ty'.ty_own β l ∗ ⌜Copyable ty'⌝ ∗ T ty')

def typed_annot_expr (n : Nat) {A : Type} (_a : A) (_v : val) (P T : IProp GF) : IProp GF :=
  iprop(P -∗ |={⊤}[∅]▷=>^[n] |={⊤}=> T)

def typed_annot_stmt {A : Type} (_a : A) (_l : loc) (P T : IProp GF) : IProp GF :=
  iprop(P -∗ |={⊤}[∅]▷=> T)

def typed_if (ot : op_type) (v : val) (P T1 T2 : IProp GF) : IProp GF := iprop%
  P -∗ |={⊤}=> (match ot with
    | BoolOp => iprop(∃ b, ⌜val_to_bool v = some b⌝ ∗ (if b then T1 else T2))
    | IntOp it => iprop(∃ n, ⌜val_to_Z v it = some n⌝ ∗ (if n ≠ 0 then T1 else T2))
    | PtrOp => iprop(∃ l, ⌜val_to_loc v = some l⌝ ∗ wp_if_precond l ∗ (if l ≠ NULL_loc then T1 else T2))
    | _ => iprop(False))

def typed_block (P : IProp GF) (b : label) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) : IProp GF :=
  stmt_block P b Q (typed_stmt_post_cond fn ls R)

def typed_switch (v : val) (ty : RefinedType GF) (it : int_type) (m : gmap Int Nat)
    (ss : List stmt) (default : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) : IProp GF := iprop%
  ty.ty_own_val v -∗ ∃ n, ⌜val_to_Z v it = some n⌝ ∗
    (match m !! n with
      | some i => iprop(∃ s, ⌜ss !! i = some s⌝ ∗ typed_stmt s fn ls R Q)
      | none => typed_stmt default fn ls R Q)

def typed_assert (ot : op_type) (v : val) (P : IProp GF) (s : stmt) (fn : function)
    (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) : IProp GF := iprop%
  P -∗ |={⊤}=> (match ot with
    | BoolOp => iprop(∃ b, ⌜val_to_bool v = some b⌝ ∗ ⌜b = true⌝ ∗ typed_stmt s fn ls R Q)
    | IntOp it => iprop(∃ n, ⌜val_to_Z v it = some n⌝ ∗ ⌜n ≠ 0⌝ ∗ typed_stmt s fn ls R Q)
    | PtrOp => iprop(∃ l, ⌜val_to_loc v = some l⌝ ∗ ⌜l ≠ NULL_loc⌝ ∗ wp_if_precond l ∗ typed_stmt s fn ls R Q)
    | _ => iprop(False))

/-- programs.v:105: `typed_bin_op`. The typing judgement for the binary operation `o` on the values `v1` and `v2` at
the operand types `ot1` and `ot2`: from the operands' ownership `P1` and `P2` (in a rule, `v1 ◁ᵥ ty1` and
`v2 ◁ᵥ ty2`), the operation is a `typed_val_expr` with continuation `T`. A typing rule for an operator is an entailment
into this judgement, registered as an instance; `RefinedC/Typing/IntegerRules.lean` has the integer ones. -/
def typed_bin_op (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF)
    (o : bin_op) (ot1 ot2 : op_type) (T : val → RefinedType GF → IProp GF) : IProp GF :=
  iprop(P1 -∗ P2 -∗ typed_val_expr (BinOp o ot1 ot2 (Val v1) (Val v2)) T)

/-- programs.v:111: `typed_un_op`. The typing judgement for the unary operation `o` (a cast is one) on the value `v`
at the operand type `ot`, from the operand's ownership `P`, with continuation `T`: `typed_bin_op`'s unary form. -/
def typed_un_op (v : val) (P : IProp GF) (o : un_op) (ot : op_type)
    (T : val → RefinedType GF → IProp GF) : IProp GF :=
  iprop(P -∗ typed_val_expr (UnOp o ot (Val v)) T)

def typed_call (v : val) (P : IProp GF) (vl : List val) (tys : List (RefinedType GF))
    (T : val → RefinedType GF → IProp GF) : IProp GF :=
  iprop(P -∗ ([∗list] v;ty ∈ vl;tys, ty.ty_own_val v) -∗ typed_val_expr (Call (Val v) (vl.map Val)) T)

def typed_copy_alloc_id (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (ot : op_type)
    (T : val → RefinedType GF → IProp GF) : IProp GF :=
  iprop(P1 -∗ P2 -∗ typed_val_expr (CopyAllocId ot (Val v1) (Val v2)) T)

def typed_cas (ot : op_type) (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF)
    (v3 : val) (P3 : IProp GF) (T : val → RefinedType GF → IProp GF) : IProp GF :=
  iprop(P1 -∗ P2 -∗ P3 -∗ typed_val_expr (CAS ot (Val v1) (Val v2) (Val v3)) T)

def typed_macro_expr (m : List expr → expr) (es : List expr)
    (T : val → RefinedType GF → IProp GF) : IProp GF := typed_val_expr (m es) T

def typed_write (atomic : Bool) (e : expr) (ot : op_type) (v : val) (ty : RefinedType GF)
    (T : IProp GF) : IProp GF :=
  let E : CoPset := if atomic then ∅ else ⊤
  iprop(∀ Φ, (∀ l, (ty.ty_own_val v ={⊤, E}=∗ ⌜has_layout_val v (ot_layout ot)⌝ ∗
    heap_mapsto_layout l 1 (ot_layout ot) ∗ ▷ (heap_mapsto l 1 v ={E, ⊤}=∗ T)) -∗ Φ (val_of_loc l)) -∗
    WP (to_rtexpr e) {{ Φ }})

def typed_read (atomic : Bool) (e : expr) (ot : op_type) (mc : Bool)
    (T : val → RefinedType GF → IProp GF) : IProp GF :=
  let E : CoPset := if atomic then ∅ else ⊤
  iprop(∀ Φ, (∀ l, (|={⊤, E}=> ∃ (v : val) (q : Qp) (ty : RefinedType GF),
    ⌜has_layout_loc l (ot_layout ot)⌝ ∗ ⌜has_layout_val v (ot_layout ot)⌝ ∗ heap_mapsto l q v ∗
    ▷ ty.ty_own_val v ∗ ▷ (∀ st, heap_mapsto l q v -∗ ty.ty_own_val v ={E, ⊤}=∗
      ∃ ty' : RefinedType GF, ty'.ty_own_val (if mc then mem_cast v ot st else v) ∗
        T (if mc then mem_cast v ot st else v) ty')) -∗ Φ (val_of_loc l)) -∗ WP (to_rtexpr e) {{ Φ }})

def typed_addr_of (e : expr) (T : loc → OwnState → RefinedType GF → IProp GF) : IProp GF :=
  iprop(∀ Φ, (∀ l β ty, ty.ty_own β l -∗ T l β ty -∗ Φ (val_of_loc l)) -∗ WP (to_rtexpr e) {{ Φ }})

def typed_read_end (atomic : Bool) (E : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (ot : op_type) (mc : Bool) (T : val → RefinedType GF → RefinedType GF → IProp GF) : IProp GF :=
  let E' : CoPset := if atomic then ∅ else E
  iprop(ty.ty_own β l ={E, E'}=∗ ∃ (q : Qp) (v : val) (ty2 : RefinedType GF),
    ⌜has_layout_loc l (ot_layout ot)⌝ ∗ ⌜has_layout_val v (ot_layout ot)⌝ ∗ heap_mapsto l q v ∗
    ▷ ty2.ty_own_val v ∗ ▷ (∀ st, heap_mapsto l q v -∗ ty2.ty_own_val v ={E', E}=∗
      ∃ ty' ty3 : RefinedType GF, ty3.ty_own_val (if mc then mem_cast v ot st else v) ∗
        ty'.ty_own β l ∗ T (if mc then mem_cast v ot st else v) ty' ty3))

def typed_write_end (atomic : Bool) (E : CoPset) (ot : op_type) (v1 : val) (ty1 : RefinedType GF)
    (l2 : loc) (β2 : OwnState) (ty2 : RefinedType GF) (T : RefinedType GF → IProp GF) : IProp GF :=
  let E' : CoPset := if atomic then ∅ else E
  iprop(ty2.ty_own β2 l2 -∗ (ty1.ty_own_val v1 ={E, E'}=∗ ⌜has_layout_val v1 (ot_layout ot)⌝ ∗
    heap_mapsto_layout l2 1 (ot_layout ot) ∗ ▷ (heap_mapsto l2 1 v1 ={E', E}=∗
      ∃ ty3, ty3.ty_own β2 l2 ∗ T ty3)))

def typed_addr_of_end (l : loc) (β : OwnState) (ty : RefinedType GF)
    (T : OwnState → RefinedType GF → RefinedType GF → IProp GF) : IProp GF :=
  iprop(ty.ty_own β l ={⊤}=∗ ∃ β2 ty2 ty', ty2.ty_own β2 l ∗ ty'.ty_own β l ∗ T β2 ty2 ty')

/-! programs.v:204–227 and 324: the place contexts and the place judgement (here rather than in
`Places.lean`, where their rules are, so that the `[instance …]` elaborator's hook below covers `typed_place`). -/
inductive place_ectx_item (GF : BundledGFunctors) [TypeG GF] where
  | DerefPCtx (o : order) (ot : op_type) (mc : Bool)
  | GetMemberPCtx (sl : struct_layout) (m : var_name)
  | GetMemberUnionPCtx (ul : union_layout) (m : var_name)
  | AnnotExprPCtx (n : Nat) {A : Type} (x : A)
  | BinOpPCtx (op : bin_op) (ot : op_type) (v : val) (ty : RefinedType GF)
  | UnOpPCtx (op : un_op)

def place_item_to_wp (Ki : place_ectx_item GF) (Φ : loc → IProp GF) (l : loc) : IProp GF :=
  match Ki with
  | .DerefPCtx o ot mc => iprop(WP (to_rtexpr (Deref o ot mc (Val (val_of_loc l)))) {{ v, ∃ l', ⌜v = val_of_loc l'⌝ ∗ Φ l' }})
  | .GetMemberPCtx sl m => iprop(WP (to_rtexpr (GetMember (Val (val_of_loc l)) sl m)) {{ v, ∃ l', ⌜v = val_of_loc l'⌝ ∗ Φ l' }})
  | .GetMemberUnionPCtx ul m => iprop(WP (to_rtexpr (GetMemberUnion (Val (val_of_loc l)) ul m)) {{ v, ∃ l', ⌜v = val_of_loc l'⌝ ∗ Φ l' }})
  | .AnnotExprPCtx n x => iprop(WP (to_rtexpr (AnnotExpr n x (Val (val_of_loc l)))) {{ v, ∃ l', ⌜v = val_of_loc l'⌝ ∗ Φ l' }})
  | .BinOpPCtx op ot v ty => iprop(ty.ty_own_val v -∗ WP (to_rtexpr (BinOp op ot PtrOp (Val v) (Val (val_of_loc l)))) {{ v, ∃ l', ⌜v = val_of_loc l'⌝ ∗ Φ l' }})
  | .UnOpPCtx op => iprop(WP (to_rtexpr (UnOp op PtrOp (Val (val_of_loc l)))) {{ v, ∃ l', ⌜v = val_of_loc l'⌝ ∗ Φ l' }})

def place_to_wp (K : List (place_ectx_item GF)) (Φ : loc → IProp GF) : loc → IProp GF :=
  K.foldr place_item_to_wp Φ

def typed_place (K : List (place_ectx_item GF)) (l1 : loc) (β1 : OwnState) (ty1 : RefinedType GF)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) : IProp GF := iprop%
  ∀ (Φ : loc → IProp GF), ty1.ty_own β1 l1 -∗
    (∀ l2 β2 ty2 typ R, ty2.ty_own β2 l2 -∗
      (∀ ty', ty'.ty_own β2 l2 ={⊤}=∗ (typ ty').ty_own β1 l1 ∗ R ty') -∗
      T l2 β2 ty2 typ R -∗ Φ l2) -∗ place_to_wp K (fun l => iprop(|={⊤}=> Φ l)) l1

/-! programs.v:37–196: the `iProp_to_Prop` wrapper classes of this file's judgments, in the file's order; their hint
modes (programs.v:343–357) are all inputs. -/

class CopyAs (l : loc) (β : OwnState) (ty : RefinedType GF) where
  copy_as_proof (T : RefinedType GF → IProp GF) : IPropToProp (copy_as l β ty T)
class TypedAnnotExpr (n : Nat) {A : Type} (a : A) (v : val) (P : IProp GF) where
  typed_annot_expr_proof (T : IProp GF) : IPropToProp (typed_annot_expr n a v P T)
class TypedAnnotStmt {A : Type} (a : A) (l : loc) (P : IProp GF) where
  typed_annot_stmt_proof (T : IProp GF) : IPropToProp (typed_annot_stmt a l P T)
class TypedIf (ot : op_type) (v : val) (P : IProp GF) where
  typed_if_proof (T1 T2 : IProp GF) : IPropToProp (typed_if ot v P T1 T2)
class TypedSwitch (v : val) (ty : RefinedType GF) (it : int_type) where
  typed_switch_proof (m : gmap Int Nat) (ss : List stmt) (dflt : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) : IPropToProp (typed_switch v ty it m ss dflt fn ls R Q)
class TypedAssert (ot : op_type) (v : val) (P : IProp GF) where
  typed_assert_proof (s : stmt) (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF)
    (Q : gmap label stmt) : IPropToProp (typed_assert ot v P s fn ls R Q)
class TypedValue (v : val) where
  typed_value_proof (T : RefinedType GF → IProp GF) : IPropToProp (typed_value v T)
class TypedBinOp (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (o : bin_op) (ot1 ot2 : op_type) where
  typed_bin_op_proof (T : val → RefinedType GF → IProp GF) : IPropToProp (typed_bin_op v1 P1 v2 P2 o ot1 ot2 T)
class TypedUnOp (v : val) (P : IProp GF) (o : un_op) (ot : op_type) where
  typed_un_op_proof (T : val → RefinedType GF → IProp GF) : IPropToProp (typed_un_op v P o ot T)
class TypedCall (v : val) (P : IProp GF) (vl : List val) (tys : List (RefinedType GF)) where
  typed_call_proof (T : val → RefinedType GF → IProp GF) : IPropToProp (typed_call v P vl tys T)
class TypedCopyAllocId (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (ot : op_type) where
  typed_copy_alloc_id_proof (T : val → RefinedType GF → IProp GF) :
    IPropToProp (typed_copy_alloc_id v1 P1 v2 P2 ot T)
class TypedCas (ot : op_type) (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (v3 : val) (P3 : IProp GF) where
  typed_cas_proof (T : val → RefinedType GF → IProp GF) : IPropToProp (typed_cas ot v1 P1 v2 P2 v3 P3 T)
class TypedMacroExpr (m : List expr → expr) (es : List expr) where
  typed_macro_expr_proof (T : val → RefinedType GF → IProp GF) : IPropToProp (typed_macro_expr m es T)
class TypedReadEnd (atomic : Bool) (E : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF) (ot : op_type)
    (memcast : Bool) where
  typed_read_end_proof (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    IPropToProp (typed_read_end atomic E l β ty ot memcast T)
class TypedWriteEnd (atomic : Bool) (E : CoPset) (ot : op_type) (v1 : val) (ty1 : RefinedType GF) (l2 : loc)
    (β2 : OwnState) (ty2 : RefinedType GF) where
  typed_write_end_proof (T : RefinedType GF → IProp GF) : IPropToProp (typed_write_end atomic E ot v1 ty1 l2 β2 ty2 T)
class TypedAddrOfEnd (l : loc) (β : OwnState) (ty : RefinedType GF) where
  typed_addr_of_end_proof (T : OwnState → RefinedType GF → RefinedType GF → IProp GF) :
    IPropToProp (typed_addr_of_end l β ty T)
/-- programs.v:327: the wrapper class of `typed_place`; hint mode all inputs (line 356). -/
class TypedPlace (P : List (place_ectx_item GF)) (l1 : loc) (β1 : OwnState) (ty1 : RefinedType GF) where
  typed_place_proof (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
    (RefinedType GF → IProp GF) → IProp GF) : IPropToProp (typed_place P l1 β1 ty1 T)



/-! programs.v:341–359: the `Hint Mode` registrations of the judgement classes, each upstream's vector verbatim — every
class here has upstream's arity (`Σ` and the `typeG` instance where upstream's class takes them, as the port's
`GF` and `[TypeG GF]`; `Learnable` takes neither in both); read by the search engine. -/
attribute [li_hint_mode + +] Learnable
attribute [li_hint_mode + + + + -] LearnAlignment
attribute [li_hint_mode + + + + +] CopyAs
attribute [li_hint_mode + + + ! -] SimpleSubsumePlace
attribute [li_hint_mode + + ! ! -] SimpleSubsumeVal
attribute [li_hint_mode + + + + +] TypedIf
attribute [li_hint_mode + + + + +] TypedAssert
attribute [li_hint_mode + + +] TypedValue
attribute [li_hint_mode + + + + + + + + +] TypedBinOp
attribute [li_hint_mode + + + + + +] TypedUnOp
attribute [li_hint_mode + + + + + +] TypedCall
attribute [li_hint_mode + + + + + + +] TypedCopyAllocId
attribute [li_hint_mode + + + + + + + + +] TypedReadEnd
attribute [li_hint_mode + + + + + + + + + +] TypedWriteEnd
attribute [li_hint_mode + + + + +] TypedAddrOfEnd
/-! programs.v:356: `Hint Mode TypedPlace + + + + + +`. -/
attribute [li_hint_mode + + + + + +] TypedPlace
attribute [li_hint_mode + + + + + + +] TypedAnnotExpr
attribute [li_hint_mode + + + + + +] TypedAnnotStmt
attribute [li_hint_mode + + + +] TypedMacroExpr

/-! ## `generate_i2p_instance_to_tc_hook ::=` (programs.v:622–641): the judgements' classes for the `[instance …]` elaborator -/

open Lean Meta in
/-- programs.v:622: `Ltac generate_i2p_instance_to_tc_hook arg c ::= lazymatch c with | typed_value ?x => constr:(TypedValue
x) | typed_bin_op ?x1 … ?x7 => constr:(TypedBinOp x1 … x7) | … | copy_as ?x1 ?x2 ?x3 => constr:(CopyAs x1 x2 x3) | _ => fail
"unknown judgement" c end`: the judgement `c` — applied to all its arguments but the continuations, as
`generate_i2p_instance` passes it — mapped to its class at the same arguments (the port's classes take the judgement's
arguments, `GF` and the `TypeG` instance included), each arm at the `lazymatch`'s exact arity (the judgement's arity less
its continuations: one, `typed_if`'s two, `typed_assert`'s five, `typed_switch`'s seven); no arm upstream's failure.
(The place contexts, `typed_place` and `TypedPlace` moved here from `Places.lean` for it: an initializer runs only in
the modules importing its own, and `Places.lean` registers `type_place_id_inst` itself.) -/
def generate_i2p_instance_to_tc_hook_override (_arg c : Expr) : MetaM Expr := do
  let c := (← instantiateMVars c).consumeMData
  let arms : List (Name × Name × Nat) := [  -- the judgement, its class, its continuations
    (``RefinedC.Iris.typed_value, ``TypedValue, 1), (``typed_bin_op, ``TypedBinOp, 1), (``typed_un_op, ``TypedUnOp, 1),
    (``typed_call, ``TypedCall, 1), (``typed_copy_alloc_id, ``TypedCopyAllocId, 1), (``typed_place, ``TypedPlace, 1),
    (``typed_read_end, ``TypedReadEnd, 1),
    (``typed_write_end, ``TypedWriteEnd, 1), (``typed_addr_of_end, ``TypedAddrOfEnd, 1), (``typed_cas, ``TypedCas, 1),
    (``typed_annot_expr, ``TypedAnnotExpr, 1), (``typed_macro_expr, ``TypedMacroExpr, 1), (``typed_if, ``TypedIf, 2),
    (``typed_assert, ``TypedAssert, 5), (``typed_switch, ``TypedSwitch, 7), (``typed_annot_stmt, ``TypedAnnotStmt, 1),
    (``copy_as, ``CopyAs, 1)]
  for (j, cls, nT) in arms do
    if c.isAppOfArity j ((← getConstInfo j).type.getForallArity - nT) then
      return mkAppN (← mkConstWithFreshMVarLevels cls) c.getAppArgs
  liNoMatch m!"unknown judgement {c}"

/-- The override registered as upstream's `::=` is: for the process, in every importer of this module (the hooks'
contract, `RefinedC/Lithium/hooks.lean`). -/
initialize generate_i2p_instance_to_tc_hook_ref.set generate_i2p_instance_to_tc_hook_override

end RefinedC.Typing
