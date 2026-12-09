/-
RefinedC/Caesium/notation.lean — the transcription of RefinedC `theories/caesium/notation.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md. The twelfth module (D-12): `notation.v` is Gallina sugar over `lang.v`
used by every generated `generated_code.v`, so generated code and the stepper need it.

Coq's `expr_scope`/`val_scope` notations are `scoped` Lean notations of the namespace `Caesium` (active under `open
Caesium`); Coq level `L` ↦ Lean precedence as recorded in CORRESPONDENCE.md (prefix level 9 ↦ `max`; 10 ↦ 100; 30 ↦ 75;
40 ↦ 70; 50 left-assoc ↦ 65; 70 ↦ 50, left-associative as Coq parses them (`e1:50 … e2:51`); 80 ↦ 30 with the trailing
statement, Coq's `s at level 200`, unannotated; 102 ↦ 8).
`Arguments … : simpl never` and `Typeclasses Opaque` have no
Lean counterpart and none is needed (Lean's `simp` and instance search do not unfold definitions): recorded no-ops.
-/
import RefinedC.Caesium.lang
set_option autoImplicit false

namespace RefinedC.Caesium

/-- `Coercion val_of_loc : loc >-> val`. -/
instance : Coe loc val := ⟨val_of_loc⟩
/-- `Coercion Val : val >-> expr`. -/
instance : Coe val expr := ⟨Val⟩
/-- `Coercion Var : var_name >-> expr`. -/
instance : Coe var_name expr := ⟨Var⟩
def string_to_varname (s : String) : var_name := s
-- `Coercion string_to_varname : string >-> var_name`: `var_name` is `String` (an `abbrev`), so the coercion is the identity
-- and is not declared — Lean's unifier applies the `Coe var_name expr` instance to a `String` directly, and a `Coe String
-- var_name` instance would never be selected; unobservable (the ledger's P-5).
/-- `Coercion it_layout : int_type >-> layout`. -/
instance : Coe int_type layout := ⟨it_layout⟩
scoped notation "☠" => MPoison
scoped notation:max "!{" ot ", " o ", " mc "} " e:max => Deref o ot mc e
scoped notation:max "!{" ot ", " o "} " e:max => Deref o ot true e
scoped notation:max "!{" ot "} " e:max => Deref Na1Ord ot true e
-- − is a unicode minus, not the normal minus to prevent parsing conflicts
scoped notation:70 "−{" ot "} " e:70 => UnOp NegOp ot e
scoped notation:65 e1:65 " +{" ot1 ", " ot2 "} " e2:66 => BinOp AddOp ot1 ot2 e1 e2
-- This conflicts with rewrite -{2}(app_nil_r vs).
scoped notation:65 e1:65 " -{" ot1 ", " ot2 "} " e2:66 => BinOp SubOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " ={" ot1 ", " ot2 ", " rit "} " e2:51 => BinOp (EqOp rit) ot1 ot2 e1 e2
scoped notation:50 e1:50 " !={" ot1 ", " ot2 ", " rit "} " e2:51 => BinOp (NeOp rit) ot1 ot2 e1 e2
scoped notation:50 e1:50 " ≤{" ot1 ", " ot2 ", " rit "} " e2:51 => BinOp (LeOp rit) ot1 ot2 e1 e2
scoped notation:50 e1:50 " <{" ot1 ", " ot2 ", " rit "} " e2:51 => BinOp (LtOp rit) ot1 ot2 e1 e2
scoped notation:50 e1:50 " ≥{" ot1 ", " ot2 ", " rit "} " e2:51 => BinOp (GeOp rit) ot1 ot2 e1 e2
scoped notation:50 e1:50 " >{" ot1 ", " ot2 ", " rit "} " e2:51 => BinOp (GtOp rit) ot1 ot2 e1 e2
scoped notation:50 e1:50 " ×{" ot1 ", " ot2 "} " e2:51 => BinOp MulOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " /{" ot1 ", " ot2 "} " e2:51 => BinOp DivOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " %{" ot1 ", " ot2 "} " e2:51 => BinOp ModOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " <<{" ot1 ", " ot2 "} " e2:51 => BinOp ShlOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " >>{" ot1 ", " ot2 "} " e2:51 => BinOp ShrOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " &{" ot1 ", " ot2 "} " e2:51 => BinOp AndOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " |{" ot1 ", " ot2 "} " e2:51 => BinOp OrOp ot1 ot2 e1 e2
scoped notation:50 e1:50 " ^{" ot1 ", " ot2 "} " e2:51 => BinOp XorOp ot1 ot2 e1 e2
scoped notation:75 e1:76 " ,{" ot1 ", " ot2 "} " e2:76 => BinOp Comma ot1 ot2 e1 e2
-- The offset must be evaluated first for the type system to work, thus the order is switched here.
scoped notation:50 e1:50 " at_offset{" ly ", " ot1 ", " ot2 "} " e2:51 => BinOp (PtrOffsetOp ly) ot2 ot1 e2 e1
scoped notation:50 e1:50 " at_neg_offset{" ly ", " ot1 ", " ot2 "} " e2:51 => BinOp (PtrNegOffsetOp ly) ot2 ot1 e2 e1
scoped notation:50 e1:50 " sub_ptr{" ly ", " ot1 ", " ot2 "} " e2:51 => BinOp (PtrDiffOp ly) ot2 ot1 e1 e2
-- The unicode ← is already part of the notation "_ ← _; _" for bind.
scoped notation:30 e1:31 " <-{" ot ", " o "} " e2 " ; " s => Assign o ot e1 e2 s
scoped notation:30 e1:31 " <-{" ot "} " e2 " ; " s => Assign Na1Ord ot e1 e2 s
scoped notation:8 "if{" ot ", " join "}: " e1 " then " s1 " else " s2:8 => IfS ot join e1 s1 s2
scoped notation:30 "expr: " e " ; " s => ExprS e s

def LogicalAnd (ot1 ot2 : op_type) (rit : int_type) (e1 e2 : expr) : expr :=
  (IfE ot1 e1 (IfE ot2 e2 (i2v 1 rit) (i2v 0 rit)) (i2v 0 rit))
scoped notation:50 e1:50 " &&{" ot1 ", " ot2 ", " rit "} " e2:51 => LogicalAnd ot1 ot2 rit e1 e2

def LogicalOr (ot1 ot2 : op_type) (rit : int_type) (e1 e2 : expr) : expr :=
  (IfE ot1 e1 (i2v 1 rit) (IfE ot2 e2 (i2v 1 rit) (i2v 0 rit)))
scoped notation:50 e1:50 " ||{" ot1 ", " ot2 ", " rit "} " e2:51 => LogicalOr ot1 ot2 rit e1 e2

def Assert (ot : op_type) (e : expr) (s : stmt) : stmt := (if{ ot, none }: e then s else StuckS)
scoped notation:30 "assert{" ot "}: " e " ; " s => Assert ot e s

def Use (o : order) (ot : op_type) (memcast : Bool) (e : expr) := Deref o ot memcast e
scoped notation:max "use{" ot ", " o ", " mc "} " e:max => Use o ot mc e
scoped notation:max "use{" ot ", " o "} " e:max => Use o ot true e
scoped notation:max "use{" ot "} " e:max => Use Na1Ord ot true e

def AddrOf (e : expr) := e
-- TODO: this breaks the sigT notation { A : Type & (A -> nat) }. See if we can do something about it.
scoped notation:max "&" e:max => AddrOf e

def LValue (e : expr) := e

def AnnotExpr (n : Nat) {A : Type} (_a : A) (e : expr) := Nat.repeat SkipE n e
def AnnotStmt (n : Nat) {A : Type} (_a : A) (s : stmt) := Nat.repeat SkipS n s
scoped notation:30 "annot: " a " ; " s => AnnotStmt 0 a s

inductive location_info : Type
  | LocationInfo (file : String) (line_start column_start line_end column_end : Int)
export location_info (LocationInfo)

def LocInfo {B : Type} (_a : location_info) (b : B) := b
scoped notation:30 "locinfo: " a " ; " b => LocInfo (B := stmt) a b
/-- `Notation LocInfoE := (LocInfo (B:=expr))`. -/
abbrev LocInfoE : location_info → expr → expr := LocInfo (B := expr)

def MacroE (m : List expr → expr) (es : List expr) := m es

-- One could probably get rid of this type class by swallowing the
-- substitutions in MacroE, i.e. make it parametrized by a list of names
-- and a list of expressions which are substituted in m. (Then one can
-- maybe also get rid of es?)
class MacroWfSubst (m : List expr → expr) : Prop where
  macro_wf_subst : ∀ (x : var_name) (v : val) (es : List expr), subst x v (m es) = m (List.map (subst x v) es)
export MacroWfSubst (macro_wf_subst)

/-- The source expansion must agree with the imported macro at this use
    (`notation.v:138–149`). Generated code supplies the proof by reflexivity. -/
abbrev CheckedMacroE (m : List expr → expr) (es : List expr) (source : expr)
    (_ : MacroE m es = source) : expr := MacroE m es

theorem annot_expr_S {A : Type} (n : Nat) (a : A) (e : expr) :
    AnnotExpr (n + 1) a e = SkipE (AnnotExpr n a e) := rfl
/-- Proof tooling (not an item): `Nat.iter_succ_r`. -/
private theorem Nat.repeat_succ_r {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x)); rw [ih]
theorem annot_expr_S_r {A : Type} (n : Nat) (a : A) (e : expr) :
    AnnotExpr (n + 1) a e = (AnnotExpr n a (SkipE e)) := by
  unfold AnnotExpr; exact Nat.repeat_succ_r _ _ _
theorem annot_stmt_S {A : Type} (n : Nat) (a : A) (s : stmt) :
    AnnotStmt (n + 1) a s = SkipS (AnnotStmt n a s) := rfl
theorem annot_stmt_S_r {A : Type} (n : Nat) (a : A) (s : stmt) :
    AnnotStmt (n + 1) a s = (AnnotStmt n a (SkipS s)) := by
  unfold AnnotStmt; exact Nat.repeat_succ_r _ _ _

/-! *** Layouts and structs -/
def StructInit (ly : struct_layout) (fs : List (String × expr)) : expr :=
  let fs : gmap String expr := list_to_map fs
  let fn := fun (idly : Option var_name × layout) =>
    (idly.1 >>= fun x => fs !! x).getD (Val (replicate (ly_size idly.2) MPoison))
  Concat (List.map fn (sl_members ly))

def GetMember (e : expr) (s : struct_layout) (m : var_name) : expr :=
  (e at_offset{u8, PtrOp, IntOp size_t} Val ((offset_of s.sl_members m >>= (fun m => val_of_Z (m : Int) size_t none)).getD [MPoison]))
scoped notation:100 e:100 " at{" s "} " m:max => GetMember e s m

def OffsetOf (s : struct_layout) (m : var_name) : expr :=
  ((Val <$> (offset_of s.sl_members m >>= (fun m => val_of_Z (m : Int) size_t none))).getD StuckE)

def GetMemberUnion (e : expr) (_ul : union_layout) (_m : var_name) : expr := (e)
scoped notation:100 e:100 " at_union{" ul "} " m:max => GetMemberUnion e ul m

def OffsetOfUnion (_ul : union_layout) (_m : var_name) : expr := (i2v 0 size_t)

/-! *** Tests (Coq: `Example … Abort.` — the notations checked by `rfl`, not items) -/
example (l : loc) (ly ot : op_type) :
    (l <-{ly} use{ot}(&l +{PtrOp, IntOp size_t} (l ={PtrOp, PtrOp, i32} l)); ExprS (Call l [ (l : expr), (l : expr)]) (l <-{ly, ScOrd} l; Goto "a")) =
    (Assign Na1Ord ly l (Use Na1Ord ot true (BinOp AddOp PtrOp (IntOp size_t) (AddrOf l) (BinOp (EqOp i32) PtrOp PtrOp l l))))
        (ExprS (Call l [ Val (val_of_loc l), Val (val_of_loc l)]) ((Assign ScOrd ly l l) (Goto "a"))) := rfl

example (l : loc) (s : struct_layout) (ot : op_type) :
    (!{ot} (!{ot, ScOrd} l) at{s} "a") = GetMember (Deref Na1Ord ot true (Deref ScOrd ot true l)) s "a" := rfl

end RefinedC.Caesium
