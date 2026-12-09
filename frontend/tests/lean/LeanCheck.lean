/-
LeanCheck.lean — the check support of the Lean printer's speedbump (`scripts/upstream/check-frontend-lean.sh`): the
command `map_check f : lhs = rhs` asks THE KERNEL whether the generated module's `impl_f` (at the harness's locations)
is equal to the map's term as `caesium-map-lean` quoted it, and prints one verdict line per function:

    MAPCHECK f EQUAL rfl        — `Eq.refl lhs : lhs = rhs` accepted by the kernel (definitional equality)
    MAPCHECK f EQUAL decide     — not definitionally equal (a `gmap` built in another insertion order is the known
                                  cause: Switch maps whose cases are not ascending), but `decide (lhs = rhs)` reduces to
                                  `true` in the kernel, and `of_decide_eq_true (Eq.refl true)` is accepted
    MAPCHECK f DIFFERENT …      — `decide (lhs = rhs)` reduces to `false`: the terms differ
    MAPCHECK f STUCK …          — neither: the kernel's reduction did not reach a Boolean (the head it stopped at)
    MAPCHECK f ERROR …          — the terms do not elaborate (an `impl_f` missing from the generated module, a name
                                  the module does not provide): red
    MAPCHECK f UNMAPPED …       — the map refused the function (`map_check_unmapped`): red
    MAPCHECK-TOTAL n            — the number of functions the quoter listed (`map_check_summary`), for the script

Nothing here is a proof of the project's claims: the equalities are added to the environment of a check module and
the kernel's acceptance is the verdict. The decidable equality on the port's syntax is tool-side (`DecidableEq` on
`struct_layout`/`union_layout` through the port's `struct_layout_eq`/`union_layout_eq`, derived on the rest; the
`gmap` counterpart's instance is Std's, by `toList`).
-/
import RefinedC.Caesium
import Lean
set_option autoImplicit false

namespace LeanCheck
open RefinedC.Caesium Lean Elab Command Meta

/-! ## Decidable equality on the port's syntax (tool-side) -/

instance : DecidableEq struct_layout := fun a b =>
  decidable_of_iff (a.sl_members = b.sl_members) ⟨struct_layout_eq a b, fun h => h ▸ rfl⟩
instance : DecidableEq union_layout := fun a b =>
  decidable_of_iff (a.ul_members = b.ul_members) ⟨union_layout_eq a b, fun h => h ▸ rfl⟩
/- The deriving handler (`Lean.Elab.Deriving.DecEq`) refuses the port's nested inductives (`op_type`, `expr`, `stmt`
carry lists of themselves), so its alternatives — one per pair of constructors, `injection` on a mismatch — are written
out here, structurally recursive with the list in a `mutual` block so that the kernel can reduce them. A same-constructor
pair is decided by `decidable_of_iff` on the conjunction of the fields' equalities rather than by the handler's
`subst` chain: a cast along a field's equality proof in the DECIDABLE VALUE is stuck in the kernel when that equality
is propositional only (a `gmap` built in another insertion order, the case this second path exists for), while the
conjunction's instance reduces to `isTrue`/`isFalse` field by field and the casts sit in the proofs, where they are
irrelevant. -/
mutual
def decEqOpType (a b : op_type) : Decidable (a = b) :=
  match a, b with
  | @op_type.BoolOp , @op_type.BoolOp  => isTrue rfl
  | op_type.BoolOp .., op_type.IntOp .. => isFalse (by intro h; injection h)
  | op_type.BoolOp .., op_type.PtrOp .. => isFalse (by intro h; injection h)
  | op_type.BoolOp .., op_type.StructOp .. => isFalse (by intro h; injection h)
  | op_type.BoolOp .., op_type.UntypedOp .. => isFalse (by intro h; injection h)
  | @op_type.IntOp a0, @op_type.IntOp b0 => (decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | op_type.IntOp .., op_type.BoolOp .. => isFalse (by intro h; injection h)
  | op_type.IntOp .., op_type.PtrOp .. => isFalse (by intro h; injection h)
  | op_type.IntOp .., op_type.StructOp .. => isFalse (by intro h; injection h)
  | op_type.IntOp .., op_type.UntypedOp .. => isFalse (by intro h; injection h)
  | @op_type.PtrOp , @op_type.PtrOp  => isTrue rfl
  | op_type.PtrOp .., op_type.BoolOp .. => isFalse (by intro h; injection h)
  | op_type.PtrOp .., op_type.IntOp .. => isFalse (by intro h; injection h)
  | op_type.PtrOp .., op_type.StructOp .. => isFalse (by intro h; injection h)
  | op_type.PtrOp .., op_type.UntypedOp .. => isFalse (by intro h; injection h)
  | @op_type.StructOp a0 a1, @op_type.StructOp b0 b1 => (let inst1 := decEqOpTypes a1 b1; decidable_of_iff (a0 = b0 ∧ a1 = b1) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | op_type.StructOp .., op_type.BoolOp .. => isFalse (by intro h; injection h)
  | op_type.StructOp .., op_type.IntOp .. => isFalse (by intro h; injection h)
  | op_type.StructOp .., op_type.PtrOp .. => isFalse (by intro h; injection h)
  | op_type.StructOp .., op_type.UntypedOp .. => isFalse (by intro h; injection h)
  | @op_type.UntypedOp a0, @op_type.UntypedOp b0 => (decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | op_type.UntypedOp .., op_type.BoolOp .. => isFalse (by intro h; injection h)
  | op_type.UntypedOp .., op_type.IntOp .. => isFalse (by intro h; injection h)
  | op_type.UntypedOp .., op_type.PtrOp .. => isFalse (by intro h; injection h)
  | op_type.UntypedOp .., op_type.StructOp .. => isFalse (by intro h; injection h)
termination_by structural a
def decEqOpTypes (a b : List op_type) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | x :: xs, y :: ys => (let inst0 := decEqOpType x y; let inst1 := decEqOpTypes xs ys; decidable_of_iff (x = y ∧ xs = ys) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | [], _ :: _ => isFalse (by intro h; injection h)
  | _ :: _, [] => isFalse (by intro h; injection h)
termination_by structural a
end
instance : DecidableEq op_type := decEqOpType

deriving instance DecidableEq for un_op
deriving instance DecidableEq for bin_op
deriving instance DecidableEq for order

mutual
def decEqExpr (a b : expr) : Decidable (a = b) :=
  match a, b with
  | @expr.Var a0, @expr.Var b0 => (decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | expr.Var .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.Var .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.Val a0, @expr.Val b0 => (decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | expr.Val .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.Val .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.UnOp a0 a1 a2, @expr.UnOp b0 b1 b2 => (let inst2 := decEqExpr a2 b2; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) ⟨fun ⟨h0, h1, h2⟩ => by rw [h0, h1, h2], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩)
  | expr.UnOp .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.UnOp .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.BinOp a0 a1 a2 a3 a4, @expr.BinOp b0 b1 b2 b3 b4 => (let inst3 := decEqExpr a3 b3; let inst4 := decEqExpr a4 b4; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) ⟨fun ⟨h0, h1, h2, h3, h4⟩ => by rw [h0, h1, h2, h3, h4], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  | expr.BinOp .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.BinOp .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.CopyAllocId a0 a1 a2, @expr.CopyAllocId b0 b1 b2 => (let inst1 := decEqExpr a1 b1; let inst2 := decEqExpr a2 b2; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) ⟨fun ⟨h0, h1, h2⟩ => by rw [h0, h1, h2], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩)
  | expr.CopyAllocId .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.CopyAllocId .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.Deref a0 a1 a2 a3, @expr.Deref b0 b1 b2 b3 => (let inst3 := decEqExpr a3 b3; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) ⟨fun ⟨h0, h1, h2, h3⟩ => by rw [h0, h1, h2, h3], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩⟩)
  | expr.Deref .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.Deref .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.CAS a0 a1 a2 a3, @expr.CAS b0 b1 b2 b3 => (let inst1 := decEqExpr a1 b1; let inst2 := decEqExpr a2 b2; let inst3 := decEqExpr a3 b3; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) ⟨fun ⟨h0, h1, h2, h3⟩ => by rw [h0, h1, h2, h3], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩⟩)
  | expr.CAS .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.CAS .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.Call a0 a1, @expr.Call b0 b1 => (let inst0 := decEqExpr a0 b0; let inst1 := decEqExprs a1 b1; decidable_of_iff (a0 = b0 ∧ a1 = b1) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | expr.Call .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.Call .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.Concat a0, @expr.Concat b0 => (let inst0 := decEqExprs a0 b0; decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | expr.Concat .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.Concat .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.IfE a0 a1 a2 a3, @expr.IfE b0 b1 b2 b3 => (let inst1 := decEqExpr a1 b1; let inst2 := decEqExpr a2 b2; let inst3 := decEqExpr a3 b3; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) ⟨fun ⟨h0, h1, h2, h3⟩ => by rw [h0, h1, h2, h3], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩⟩)
  | expr.IfE .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.IfE .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.Alloc a0 a1, @expr.Alloc b0 b1 => (let inst1 := decEqExpr a1 b1; decidable_of_iff (a0 = b0 ∧ a1 = b1) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | expr.Alloc .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.SkipE .. => isFalse (by intro h; injection h)
  | expr.Alloc .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.SkipE a0, @expr.SkipE b0 => (let inst0 := decEqExpr a0 b0; decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | expr.SkipE .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.SkipE .., expr.StuckE .. => isFalse (by intro h; injection h)
  | @expr.StuckE , @expr.StuckE  => isTrue rfl
  | expr.StuckE .., expr.Var .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.Val .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.UnOp .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.BinOp .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.CopyAllocId .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.Deref .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.CAS .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.Call .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.Concat .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.IfE .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.Alloc .. => isFalse (by intro h; injection h)
  | expr.StuckE .., expr.SkipE .. => isFalse (by intro h; injection h)
termination_by structural a
def decEqExprs (a b : List expr) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | x :: xs, y :: ys => (let inst0 := decEqExpr x y; let inst1 := decEqExprs xs ys; decidable_of_iff (x = y ∧ xs = ys) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | [], _ :: _ => isFalse (by intro h; injection h)
  | _ :: _, [] => isFalse (by intro h; injection h)
termination_by structural a
end
instance : DecidableEq expr := decEqExpr

mutual
def decEqStmt (a b : stmt) : Decidable (a = b) :=
  match a, b with
  | @stmt.Goto a0, @stmt.Goto b0 => (decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | stmt.Goto .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.Goto .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.Return a0, @stmt.Return b0 => (decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | stmt.Return .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.Return .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.IfS a0 a1 a2 a3 a4, @stmt.IfS b0 b1 b2 b3 b4 => (let inst3 := decEqStmt a3 b3; let inst4 := decEqStmt a4 b4; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) ⟨fun ⟨h0, h1, h2, h3, h4⟩ => by rw [h0, h1, h2, h3, h4], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  | stmt.IfS .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.IfS .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.Switch a0 a1 a2 a3 a4, @stmt.Switch b0 b1 b2 b3 b4 => (let inst3 := decEqStmts a3 b3; let inst4 := decEqStmt a4 b4; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) ⟨fun ⟨h0, h1, h2, h3, h4⟩ => by rw [h0, h1, h2, h3, h4], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  | stmt.Switch .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.Switch .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.Assign a0 a1 a2 a3 a4, @stmt.Assign b0 b1 b2 b3 b4 => (let inst4 := decEqStmt a4 b4; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) ⟨fun ⟨h0, h1, h2, h3, h4⟩ => by rw [h0, h1, h2, h3, h4], fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  | stmt.Assign .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.Assign .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.Free a0 a1 a2, @stmt.Free b0 b1 b2 => (let inst2 := decEqStmt a2 b2; decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) ⟨fun ⟨h0, h1, h2⟩ => by rw [h0, h1, h2], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩)
  | stmt.Free .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.Free .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.SkipS a0, @stmt.SkipS b0 => (let inst0 := decEqStmt a0 b0; decidable_of_iff (a0 = b0) ⟨fun h0 => by rw [h0], fun h => by cases h; exact rfl⟩)
  | stmt.SkipS .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.StuckS .. => isFalse (by intro h; injection h)
  | stmt.SkipS .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.StuckS , @stmt.StuckS  => isTrue rfl
  | stmt.StuckS .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.StuckS .., stmt.ExprS .. => isFalse (by intro h; injection h)
  | @stmt.ExprS a0 a1, @stmt.ExprS b0 b1 => (let inst1 := decEqStmt a1 b1; decidable_of_iff (a0 = b0 ∧ a1 = b1) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | stmt.ExprS .., stmt.Goto .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.Return .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.IfS .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.Switch .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.Assign .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.Free .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.SkipS .. => isFalse (by intro h; injection h)
  | stmt.ExprS .., stmt.StuckS .. => isFalse (by intro h; injection h)
termination_by structural a
def decEqStmts (a b : List stmt) : Decidable (a = b) :=
  match a, b with
  | [], [] => isTrue rfl
  | x :: xs, y :: ys => (let inst0 := decEqStmt x y; let inst1 := decEqStmts xs ys; decidable_of_iff (x = y ∧ xs = ys) ⟨fun ⟨h0, h1⟩ => by rw [h0, h1], fun h => by cases h; exact ⟨rfl, rfl⟩⟩)
  | [], _ :: _ => isFalse (by intro h; injection h)
  | _ :: _, [] => isFalse (by intro h; injection h)
termination_by structural a
end
instance : DecidableEq stmt := decEqStmt

/-- `function`'s equality by the conjunction of its fields' (the handler's `subst` chain is stuck on `f_code`, see above). -/
instance : DecidableEq function := fun a b =>
  decidable_of_iff (a.f_args = b.f_args ∧ a.f_local_vars = b.f_local_vars ∧ a.f_code = b.f_code ∧ a.f_init = b.f_init)
    ⟨fun ⟨h1, h2, h3, h4⟩ => by cases a; cases b; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## The commands -/

/-- The kernel's verdict on a declaration, synchronously (`Lean.addDecl` checks asynchronously and reports later), on
the kernel environment: `none` when the kernel accepts, its message otherwise. The declaration is not kept: the verdict
is the point. -/
def tryAddDecl (d : Declaration) : TermElabM (Option String) := do
  match (← getEnv).toKernelEnv.addDecl (← getOptions) d with
  | .ok _ => pure none
  | .error e => pure (some (← (e.toMessageData (← getOptions)).toString))

def firstLine (s : String) : String :=
  match s.splitOn "\n" with
  | l :: _ => l
  | [] => s

syntax (name := mapCheck) "map_check " ident " : " term:51 " = " term : command
syntax (name := mapCheckUnmapped) "map_check_unmapped " ident str : command
syntax (name := mapCheckSummary) "map_check_summary " num : command

@[command_elab mapCheck] def elabMapCheck : CommandElab := fun stx => do
  let f := stx[1].getId.toString
  let lhsStx : Term := ⟨stx[3]⟩
  let rhsStx : Term := ⟨stx[5]⟩
  liftTermElabM do
    let fnTy := mkConst ``RefinedC.Caesium.function
    let res ← try Term.withoutErrToSorry do
        let lhs ← Term.elabTermEnsuringType lhsStx (some fnTy)
        let rhs ← Term.elabTermEnsuringType rhsStx (some fnTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        let lhs ← instantiateMVars lhs
        let rhs ← instantiateMVars rhs
        if lhs.hasMVar || rhs.hasMVar || lhs.hasFVar || rhs.hasFVar then
          throwError "metavariables or free variables remain in the elaborated terms"
        if lhs.hasSorry || rhs.hasSorry then
          throwError "the elaborated terms depend on sorryAx"
        pure (some (lhs, rhs))
      catch e =>
        logInfo m!"MAPCHECK {f} ERROR {firstLine (← e.toMessageData.toString)}"
        pure none
    let some (lhs, rhs) := res | return
    let ty := mkApp3 (mkConst ``Eq [Level.one]) fnTy lhs rhs
    let name := Name.mkSimple s!"map_check_{f}"
    -- 1. definitional equality: `Eq.refl lhs : lhs = rhs`
    let rflDecl := Declaration.thmDecl
      { name := name ++ `rfl, levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl [Level.one]) fnTy lhs }
    match ← tryAddDecl rflDecl with
    | none => logInfo m!"MAPCHECK {f} EQUAL rfl"
    | some rflMsg =>
      -- 2. the decidable equality, reduced by the kernel
      let inst ← try synthInstance (mkApp (mkConst ``Decidable) ty)
        catch e =>
          logInfo m!"MAPCHECK {f} ERROR no Decidable instance: {firstLine (← e.toMessageData.toString)}"
          return
      let dec := mkApp2 (mkConst ``Decidable.decide) ty inst
      let env ← getEnv
      match Kernel.whnf env {} dec with
      | .error e =>
        logInfo m!"MAPCHECK {f} STUCK the kernel's reduction of decide failed: {firstLine (← (e.toMessageData (← getOptions)).toString)} (rfl: {firstLine rflMsg})"
      | .ok r =>
        if r.isConstOf ``Bool.false then
          logInfo m!"MAPCHECK {f} DIFFERENT decide reduces to false (rfl: {firstLine rflMsg})"
        else if r.isConstOf ``Bool.true then
          let decDecl := Declaration.thmDecl
            { name := name ++ `decide, levelParams := [], type := ty,
              value := mkApp3 (mkConst ``of_decide_eq_true) ty inst
                (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) }
          match ← tryAddDecl decDecl with
          | none => logInfo m!"MAPCHECK {f} EQUAL decide (not rfl: {firstLine rflMsg})"
          | some m => logInfo m!"MAPCHECK {f} STUCK decide reduced to true but the kernel rejected the proof: {firstLine m}"
        else
          logInfo m!"MAPCHECK {f} STUCK decide reduced to a non-Boolean head {r.getAppFn} (rfl: {firstLine rflMsg})"

@[command_elab mapCheckUnmapped] def elabMapCheckUnmapped : CommandElab := fun stx => do
  let f := stx[1].getId.toString
  let msg := (stx[2].isStrLit?).getD "?"
  logInfo m!"MAPCHECK {f} UNMAPPED {msg}"

@[command_elab mapCheckSummary] def elabMapCheckSummary : CommandElab := fun stx => do
  let n := (stx[1].isNatLit?).getD 0
  logInfo m!"MAPCHECK-TOTAL {n}"

end LeanCheck
